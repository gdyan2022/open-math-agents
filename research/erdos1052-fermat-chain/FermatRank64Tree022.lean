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
import FermatRank60Sets09
import FermatRank60Sets14
import FermatRank60Sets15
import FermatRank60Sets16
import FermatRank62Sets01
import FermatRank62Sets03
import FermatRank62Sets05
import FermatRank62Sets12
import FermatRank62Sets16
import FermatRank62Sets22
import FermatRank64NineGate
import FermatRank64Tree021

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank64Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n751 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab442 FermatRank60Midwindow.lab1260) : False:=by
  exact c.finish FermatRank60Midwindow.lab442 FermatRank60Midwindow.lab1260 h 1219767446077951 38 981881330076137116935132188234446648540592896094886155367069146119879179409444074143856080450048019243203551035392 490940665038072650345095940128877032906413738330762047173418046931138387715311339672338963534562788359738401186789 [4559213988046418,4923524621177834,5377056211925601,5957158035088298,6725406651040139,7791052507966521,9368231154862845,11941580999376546,16890534135043617]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n747 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab442 FermatRank58Midwindow.lab68) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:323137607512171∈X
  · exact n748 c card cover (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n751 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n753 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab472 FermatRank60Midwindow.lab721) : False:=by
  exact c.finish FermatRank60Midwindow.lab472 FermatRank60Midwindow.lab721 h 1219767446077951 38 479441558787225173656476722809083238284325872595388844343212326088983727849697592013820230547001935818357997568 239720779393614694653172614690005246516198125853760838952505416686035556597456518832677342179367484655225143189 [4321701232832429,4640659185715242,5032728930995953,5526302617710594,6166659385539734,7030713281516905,8260487848851460,10150506444603962,13427586619973046]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n754 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab18 FermatRank60Midwindow.lab1252) : False:=by
  exact c.finish FermatRank58Midwindow.lab18 FermatRank60Midwindow.lab1252 h 1219767446077951 39 1828896496586756998552255683083919153624387264428448221398646284118069669994421441375941187981605565628416 914448248293389369770956877625310451950821242335549193238924055172739678209911986870557211001326470652901 [3280759730291372,3433426120795143,3610519184820743,3818411112542491,4065901601192116,4365495493864915,4735582283783950,5204359228047920,5817375811698343,6653308575309835]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n752 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab18 FermatRank60Midwindow.lab1264) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:323137607512171∈X
  · exact n753 c card cover (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n754 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n746 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab18 FermatRank58Midwindow.lab68) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n747 c card cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n752 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n742 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab18 FermatRank58Midwindow.lab75) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n743 c card cover (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n746 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n757 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab275 FermatRank60Midwindow.lab1191) : False:=by
  exact c.finish FermatRank60Midwindow.lab275 FermatRank60Midwindow.lab1191 h 1219767446077951 38 914448248293378499276127841541959576812193632214224110699323142059034834997210720687970593990802782814208 457224124146694079417146175481033104052160931275968073080316532114936233714804263891776006263696254531583 [3597372969171778,3797428539538150,4034243065706646,4318972838083950,4667796830334064,5105101771139248,5669442988325429,6425582862762636,7491316341342772]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n758 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab210 FermatRank60Midwindow.lab1201) : False:=by
  exact c.finish FermatRank60Midwindow.lab210 FermatRank60Midwindow.lab1201 h 1219767446077951 39 111626983434250305087417949406977487403832230494900404138100969489628275756495449302730785399267917824 55813491717126020329979977870625013440901968179732920445316406594416322612157616099740559979841050493 [2508366690857650,2580095397740480,2660280234064944,2750510209716948,2852799064341251,2969737337773291,3104714816825335,3262254531722719,3448529515548545,3672190711397566]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n756 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab210 FermatRank60Midwindow.lab1221) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:200613794127871∈X
  · exact n757 c card cover (admitChoice h (req 200613794127871 hp) (FermatRank56Midwindow.kill200613794127871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n758 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n761 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab460 FermatRank60Midwindow.lab1245) : False:=by
  exact c.finish FermatRank60Midwindow.lab460 FermatRank60Midwindow.lab1245 h 1219767446077951 38 239717121600619413314241256893175451303855687523165565275163365751923627785508807164027363391125004698047741952 119858560800311265331083986590236475416243085747154922244283769939665181709127390622054689409742570864987140361 [2922115476028703,3036657650290691,3167725660677615,3319174021269565,3496157010435716,3705726968136668,3957796587665217,4266752710881617,4654301684416636]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n762 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab271 FermatRank60Midwindow.lab1242) : False:=by
  exact c.finish FermatRank60Midwindow.lab271 FermatRank60Midwindow.lab1242 h 1219767446077951 39 446507933737001220349671797627909949615328921979601616552403877958513103025981797210923141597071671296 223253966868504306590267751269606753642601467527996489131741192021352586517266625362369615256230621449 [2355499501718130,2414665504080002,2480334806122975,2553641988813345,2636001851171575,2729201613427140,2835532091089916,2957978513088241,3100505218082021,3268492925414275]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n760 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab271 FermatRank60Midwindow.lab1245) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n761 c card cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n762 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n765 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab459 FermatRank62Midwindow.lab998) : False:=by
  exact c.finish FermatRank62Midwindow.lab459 FermatRank62Midwindow.lab998 h 1219767446077951 38 1828924403332615561128527537571270897996238222486071946499680809360442077063360565238266870677955382607872 914462201666320235474651548559461416325150471857950852086022547604174015966025020960604389328373335979499 [2790029199841931,2890602251255767,3004940038908667,3136075969491705,3288005432264667,3466099977330203,3677755644046154,3933445940568725,4248508339015277]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n766 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab314 FermatRank62Midwindow.lab1789) : False:=by
  exact c.finish FermatRank60Midwindow.lab314 FermatRank62Midwindow.lab1789 h 1219767446077951 39 6976686464640644067963621837936092962739514405931275258631310593101767234780965581420674087454244864 3488343232320380340194615484589895930983279980610524112015405447867073322350973658299120406678497691 [2333291419844060,2390725361856125,2454406229027718,2525411826444248,2605083032451457,2695109279171465,2797649679834344,2915508441215258,3052395235908051,3213322758150508]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n764 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab314 FermatRank60Midwindow.lab1268) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:323137607512171∈X
  · exact n765 c card cover (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n766 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n769 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab462 FermatRank62Midwindow.lab1001) : False:=by
  exact c.finish FermatRank62Midwindow.lab462 FermatRank62Midwindow.lab1001 h 1219767446077951 38 7671064940595602778503627564945331812549213961526221509491397217423739645595161472221123688752030973093727961088 3835532470297858516909748014554633776032309920352464505294039193549937531717805690017884208776413892442260116459 [2551307705264459,2628868895913963,2716024725654195,2814672917171241,2927246985062057,3056919686543319,3207906796239546,3385934089460410,3598979896601472]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n770 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab298 FermatRank62Midwindow.lab1792) : False:=by
  exact c.finish FermatRank62Midwindow.lab298 FermatRank62Midwindow.lab1792 h 1219767446077951 39 29262343945388111976836090929342706457990196230855171542378340545889114719910743062015059007705689050054656 14631171972694319188269431910518068269616341658083820946186656420021182357814213188035648716474568217618331 [2167994031642769,2213271930887104,2263090704249845,2318169513129208,2379387845867755,2447832833131060,2524864370691767,2612206391791397,2712077417911255,2827381632039322]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n768 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab298 FermatRank62Midwindow.lab1798) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:323137607512171∈X
  · exact n769 c card cover (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n770 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n772 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab455 FermatRank62Midwindow.lab1288) : False:=by
  exact c.finish FermatRank62Midwindow.lab455 FermatRank62Midwindow.lab1288 h 828652498124287 39 14288471901036059071316621387275553890595611113172437082028756323128453727057504415923959927171526426624 7144235950518161325686446118792662218970956440796049276871279664442273209163356251755216001155541373931 [2114159971070784,2204142508428517,2307670320817003,2428050847783812,2569763736696514,2739030639729238,2944753168569789,3200130018852921,3525605757486763,3954634149267158]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n773 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set375 FermatRank62Midwindow.lab1802) : False:=by
  exact c.finish FermatRank56Midwindow.set375 FermatRank62Midwindow.lab1802 h 828652498124287 40 54505363005005031780965795608875726271402456296338087958057114008607556521726293604849016308236288 27252681502503102959568390718039400132293301892323579767212481023988594510722467660724350880737179 [1856863675907667,1917882998079369,1986601635866046,2064574945458739,2153807464471438,2256927682770039,2377451300503774,2520190058787374,2691909589552059,2902433235896311,3166589494083596]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n771 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set375 FermatRank62Midwindow.lab1805) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:323137607512171∈X
  · exact n772 c card cover (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n773 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n767 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set375 FermatRank60Midwindow.lab1292) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n768 c card cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n771 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n763 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set375 FermatRank60Midwindow.lab1296) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163124531071∈X
  · exact n764 c card cover (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n767 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n759 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set375 FermatRank60Midwindow.lab1303) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:200613794127871∈X
  · exact n760 c card cover (admitChoice h (req 200613794127871 hp) (FermatRank56Midwindow.kill200613794127871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n763 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n755 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set375 FermatRank58Midwindow.lab86) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n756 c card cover (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n759 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n741 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set375 FermatRank56Midwindow.set723) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n742 c card cover (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n755 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n776 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab218 FermatRank60Midwindow.lab1207) : False:=by
  exact c.finish FermatRank60Midwindow.lab218 FermatRank60Midwindow.lab1207 h 1219767446077951 39 53227081378768055205178920593985786370596109113411319244330001320641524900292701690805759246336 26613540689384562651709528828598342638016172925385243529754679296640945054505292118533888255741 [1939874392753052,1970487688789140,2003819425795133,2040248521297955,2080227746223442,2124302639660259,2173136550628510,2227544254481984,2288537776672735,2357389928823279]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n777 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab15 FermatRank60Midwindow.lab1276) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n775 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab15 FermatRank58Midwindow.lab73) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n776 c card cover (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n777 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n779 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab197 FermatRank60Midwindow.lab1217) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n781 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab134 FermatRank62Midwindow.lab1782) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)

end FermatRank64Midwindow
#print axioms FermatRank64Midwindow.n781
