import BinaryRank56Clash12
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank60Clash01
import FermatRank60Clash02
import FermatRank60Sets00
import FermatRank60Sets06
import FermatRank60Sets09
import FermatRank60Sets11
import FermatRank62Sets06
import FermatRank62Sets14
import FermatRank64NineGate
import FermatRank64Sets01
import FermatRank64Sets02
import FermatRank64Sets05
import FermatRank64Sets06
import FermatRank64Sets08
import FermatRank66Sets00
import FermatRank66Sets01
import FermatRank66Sets02
import FermatRank66Sets03
import FermatRank68Sets01
import FermatRank68Sets02
import FermatRank68Sets03

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank68Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n435 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab771 FermatRank60Midwindow.lab771) : False:=by
  exact _c.finish FermatRank60Midwindow.lab771 FermatRank60Midwindow.lab771 h 3000000000000001 38 1955706253859851820803811602812815428122157112522841315393313468589417534058558439539265198516507552643559027248352384942993066426368 977853126929930328981081214256025720284960630914055147918728875321470957920971278569342493155577165315236826425357396306559641808527 [8409585377603980,8840423444232324,9345827030282331,9946987630020094,10673967220658886,11570882065998063,12705202849859842,14185566271409985,16198821764341035]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n436 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab237 FermatRank64Midwindow.lab237) : False:=by
  exact _c.finish FermatRank64Midwindow.lab237 FermatRank64Midwindow.lab237 h 3000000000000001 39 1603343539088735431987226931139583072940909043428390999738144785164097314141179929233274471790514846236144601906806784 801671769544371995703620272563769353472598125103194999900669362415673028587538767875852343956461516559843239780971377 [7305448023932081,7592182653792630,7919834233880360,8297833932473285,8738752599613486,9259725894191937,9884733168667551,10648393007542949,11602599934515722,12828837202003103]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n434 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab237 FermatRank60Midwindow.lab771) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n435 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n436 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n438 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab491 FermatRank64Midwindow.lab491) : False:=by
  exact _c.finish FermatRank64Midwindow.lab491 FermatRank64Midwindow.lab491 h 3000000000000001 39 158383559411490122443682106157933052010911408546063602930869078803721433555613162738709605196126078048139558108962258958680064 79191779705745514629483636854247634189178911341188606132297689437441554149034200684574509127018104946813944994817552065845207 [6811705667165551,7047340652277227,7314028628867633,7618341049150142,7968844294080001,8376918857481654,8858018308842595,9433670546121430,10134787582240316,11007404142080495]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n439 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab513 FermatRank62Midwindow.lab513) : False:=by
  exact _c.finish FermatRank62Midwindow.lab513 FermatRank62Midwindow.lab513 h 3000000000000001 40 129847340917941060155532929870214743427140478765024483470415466612014834098362535239421407586198771600910712832 64923670458970955020500187983738519970025917523138353895248596110633559926647037319548570671496650447908502057 [6111286562323871,6278238696437438,6464124151995754,6672357250204559,6907225774767206,7174189371187832,7480309247196104,7834881912692312,8250399707683572,8744053195211619,9340169061210064]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n437 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab513 FermatRank64Midwindow.lab491) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n438 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n439 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n433 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab513 FermatRank60Midwindow.lab771) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828648012613111∈X
  · exact n434 _c _card _cover (admitChoice h (req 828648012613111 hp) (FermatRank60Midwindow.kill828648012613111 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n437 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n442 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1148 FermatRank62Midwindow.lab1148) : False:=by
  exact _c.finish FermatRank62Midwindow.lab1148 FermatRank62Midwindow.lab1148 h 3000000000000001 39 15278955108280092350029778146975120532204352441584697776510261473354824484832487808900509363410215255027804900377753007367133331456 7639477554140093221286096119826836232114260993243388656648592380592069918001360218271192927031109677925425474208805124860762263281 [6332906242457740,6523631254127691,6737509628003540,6979029919851402,7253921052262766,7569612564473412,7935916226061480,8366064052136587,8878340889670740,9498750839214621]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n443 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab229 FermatRank64Midwindow.lab229) : False:=by
  exact _c.finish FermatRank64Midwindow.lab229 FermatRank64Midwindow.lab229 h 3000000000000001 40 12526121399130745562400210399527992757350851901784304685454256134094510266727968197134956810863397236219879702396928 6263060699565416485704663034063029129198463466447717634018186728441937976046446078952328761142143728490384902786831 [5732187803458556,5869246641837341,6020782699214115,6189217669092166,6377545262009151,6589510696602170,6829862302393962,7104711459863848,7422059509057814,7792589560297581,8230892792160196]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n441 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab229 FermatRank62Midwindow.lab1148) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n442 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n443 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n445 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab433 FermatRank64Midwindow.lab433) : False:=by
  exact _c.finish FermatRank64Midwindow.lab433 FermatRank64Midwindow.lab433 h 3000000000000001 40 1237371557902266581591266454358851968835245379266121897897414678154073699653227833896168790594734984751090297726267648114688 618685778951137847475191834558718574716270235591078439691363825893166384880666756012937074046915391356466636931473535441321 [5431022927934144,5546263035661027,5672972511165426,5812953270634756,5968405547536774,6142044391782332,6337259597443264,6558339197756403,6810788096197139,7101792687993542,7440915962283179]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n446 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab484 FermatRank60Midwindow.lab484) : False:=by
  exact _c.finish FermatRank60Midwindow.lab484 FermatRank60Midwindow.lab484 h 3000000000000001 41 1014432350921414532465101014611052683024534990351753777112620832906365891393457306557979746767177903132114944 507216175460711417758114130579162726829728756240289309552271026852980388580111427029123064658808921305846871 [5009209957926750,5094509450583959,5187372708373613,5288852458606690,5400206291464360,5522949041812463,5658922109565017,5810386472877279,5980149412417095,6171740117465593,6389657683170807,6639728883436490]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n444 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab484 FermatRank64Midwindow.lab433) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n445 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n446 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n440 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab484 FermatRank62Midwindow.lab1148) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828648012613111∈X
  · exact n441 _c _card _cover (admitChoice h (req 828648012613111 hp) (FermatRank60Midwindow.kill828648012613111 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n444 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n432 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab484 FermatRank60Midwindow.lab771) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:609883723038847∈X
  · exact n433 _c _card _cover (admitChoice h (req 609883723038847 hp) (FermatRank60Midwindow.kill609883723038847 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n440 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n451 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab904 FermatRank60Midwindow.lab904) : False:=by
  exact _c.finish FermatRank60Midwindow.lab904 FermatRank60Midwindow.lab904 h 3000000000000001 38 488926563464962955200952900703203857030539278130710328848328367147354383514639609884816299629126888160889756812088096235748266606592 244463281732483010332783004150496340418152995467923126899863785083152352138825489119268096017884721523648875769621007065876845842927 [6060813532873941,6232679012768916,6424993280691819,6641636720112594,6887537804220565,7169052581293528,7494521913905272,7875111835622022,8326120368432682]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n452 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab137 FermatRank66Midwindow.lab137) : False:=by
  exact _c.finish FermatRank66Midwindow.lab137 FermatRank66Midwindow.lab137 h 3000000000000001 39 400835884772183857996806732784895768235227260857097749934536196291024328535294982308318617947628711559036150476701696 200417942386093349884207879928673266108655424553351563950908620430270996318806031395939424886520415805817236769525777 [5501004885986372,5624396492194287,5760595470073669,5911704969701158,6080315296032663,6269653629116931,6483792577933930,6727946430424013,7008901363983767,7335656047710223]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n450 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab137 FermatRank60Midwindow.lab904) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n451 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n452 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n454 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab235 FermatRank66Midwindow.lab235) : False:=by
  exact _c.finish FermatRank66Midwindow.lab235 FermatRank66Midwindow.lab235 h 3000000000000001 39 3819738777070023087507444536743780133051088110396174444127565368338706121208121952225127340852553813756951225094438251841783332864 1909869388535025465492896020930361569914135624890459887904715460410762067642252976974984133659790206080823774372702844954057401897 [5350258701391029,5462883163583077,5586844840107874,5723946331142790,5876393771663484,6046916446209022,6238931632031343,6456775964450059,6706036901859331,6994038742674733]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n455 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab83 FermatRank66Midwindow.lab83) : False:=by
  exact _c.finish FermatRank66Midwindow.lab83 FermatRank66Midwindow.lab83 h 3000000000000001 40 3131530349782686390600052599881998189337712975446076171363564033523627566681992049283739202715849309054969925599232 1565765174891355892396016558194158989865632745761476855925094575785674001636852917677711011705336949128072609548247 [4932671773428118,5015520968338759,5105791403726249,5204526972732017,5312976982580186,5432649294704780,5565380861644413,5713432688652105,5879619691439548,6067491386872646,6281588251970417]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n453 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab83 FermatRank66Midwindow.lab235) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n454 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n455 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n449 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab83 FermatRank60Midwindow.lab904) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980794302729343∈X
  · exact n450 _c _card _cover (admitChoice h (req 980794302729343 hp) (FermatRank60Midwindow.kill980794302729343 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n453 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n457 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab143 FermatRank66Midwindow.lab306) : False:=by
  exact _c.finish lab143 FermatRank66Midwindow.lab306 h 1219767446077951 40 32461835229485265038883232467553685856785119691256120867603866653003708524590633809855351896549692900227678208 16230917614742767177606743641339493499745165827849806769508908917167619284614402512591198928895088770295552457 [4821369012235030,5216295444982627,5708498265760784,6338966575309303,7175481149621249,8338779835190005,10066830874956141,12902721575416243,18414388344308348,33771155105145491,305764485724361159]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n458 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab156 lab222) : False:=by
  exact _c.finish FermatRank64Midwindow.lab156 lab222 h 1219767446077951 41 253608087730353633116275253652763170756133747587938444278155208226591472848364326639494936691794475783028736 126804043865177997862145311876821075788206535324520701374041870940831903110890599936259412437432983229589727 [4401039668578186,4708013612171111,5080556952466188,5542190009051948,6129210103321776,6900731114943142,7959954370517326,9504689058937332,11967998358077392,16515916654257740,27735614942937589,100715718140134265]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n456 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab156 FermatRank66Midwindow.lab306) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980794302729343∈X
  · exact n457 _c _card _cover (admitChoice h (req 980794302729343 hp) (FermatRank60Midwindow.kill980794302729343 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n458 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n448 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab156 FermatRank60Midwindow.lab904) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828648012613111∈X
  · exact n449 _c _card _cover (admitChoice h (req 828648012613111 hp) (FermatRank60Midwindow.kill828648012613111 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n456 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n461 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab144 FermatRank64Midwindow.lab671) : False:=by
  exact _c.finish lab144 FermatRank64Midwindow.lab671 h 1219767446077951 40 3131530349782686390600052599881998189337712975446076171363564033523627566681992049283739202715849309054969925599232 1565765174891356863287906475611900867548512888675264277838291691948426590164195649264430452733284479897351615890031 [4582284352658447,4930815489381962,5359953478653128,5901318439903249,6605556750764742,7559185360060343,8923181547143779,11035048246718525,14742173158924507,22949109590584119,56498608279799258]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n462 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab77 lab251) : False:=by
  exact _c.finish FermatRank66Midwindow.lab77 lab251 h 1219767446077951 41 24465080857677237426562910936578110854200882620672470088777844011903340364703062885029212521217572726991952543744 12232540428838737966512101342702480907165668521819826862214539880458712387732099024996827079321045789739444054441 [4205623234407016,4479772951220029,4809354979092211,5213072580842295,5719109426930245,6372008096314181,7246553954004441,8478689819535346,10344097597602956,13499849961536537,19992669659392295,41054279114173524]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n460 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab77 FermatRank64Midwindow.lab671) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980794302729343∈X
  · exact n461 _c _card _cover (admitChoice h (req 980794302729343 hp) (FermatRank60Midwindow.kill980794302729343 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n462 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n464 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab131 FermatRank66Midwindow.lab298) : False:=by
  exact _c.finish lab131 FermatRank66Midwindow.lab298 h 1219767446077951 41 253608087730353633116275253652763170756133747587938444278155208226591472848364326639494936691794475783028736 126804043865178076490166787687380264698991048796941371598912469027051817404018851906827344594736497344038071 [4126385930465560,4387780073855426,4700834786928959,5082544279726428,5558274627187844,6167643154354633,6976162228797957,8100528982755340,9770747613927022,12511730012523155,17838938708545173,32681763004967231]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n465 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab75 lab166) : False:=by
  exact _c.finish FermatRank60Midwindow.lab75 lab166 h 1219767446077951 42 1981313185393387758720900419162212271532294903030769095923087564270245881627846301871054192904644342054912 990656592696704732634839178644129171737144549740383215681745804817631614358390397761984554623095469726881 [3833642770107265,4045064398652507,4293697237637096,4590313271866647,4950286261377089,5396342903550309,5963555776204630,6709044139527611,7732527102787653,9225139380732403,11605331741164504,15999794258809339,26840917686705515]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n463 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab75 FermatRank66Midwindow.lab298) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980794302729343∈X
  · exact n464 _c _card _cover (admitChoice h (req 980794302729343 hp) (FermatRank60Midwindow.kill980794302729343 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n465 _c _card _cover (exclude h req hp (by decide +kernel))

end FermatRank68Midwindow
#print axioms FermatRank68Midwindow.n463
