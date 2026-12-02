import BinaryRank56Clash12
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank60Clash00
import FermatRank60Clash01
import FermatRank60Clash02
import FermatRank60Clash03
import FermatRank60Sets03
import FermatRank60Sets13
import FermatRank62Sets03
import FermatRank62Sets05
import FermatRank62Sets12
import FermatRank62Sets15
import FermatRank62Sets16
import FermatRank62Sets20
import FermatRank62Sets24
import FermatRank64NineGate
import FermatRank64Sets02
import FermatRank64Sets03
import FermatRank64Sets04
import FermatRank64Sets09
import FermatRank64Sets10
import FermatRank66Sets00
import FermatRank66Sets01
import FermatRank66Sets03
import FermatRank66Sets04
import FermatRank66Sets05
import FermatRank68Sets01
import FermatRank68Sets02
import FermatRank68Sets03
import FermatRank68Sets04
import FermatRank68Sets05
import FermatRank70Tree052

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank70Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1739 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab279 FermatRank62Midwindow.lab1656) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n1740 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1741 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1735 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab279 FermatRank60Midwindow.lab1094) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:245191092879871∈X
  · exact n1736 _c _card _cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1739 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1715 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab279 FermatRank60Midwindow.lab1099) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:207163569995743∈X
  · exact n1716 _c _card _cover (admitChoice h (req 207163569995743 hp) (FermatRank60Midwindow.kill207163569995743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1735 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1750 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab994 FermatRank62Midwindow.lab994) : False:=by
  exact _c.finish FermatRank62Midwindow.lab994 FermatRank62Midwindow.lab994 h 3000000000000001 41 2230726292678521737893007598658393751978140757982313514593883119446862113316666322036176254471079054407342338120261566464 1115363146339265378555464238654476431364824597045461735841287378690626552253835354863942953449961246145091530535319414873 [10140544202629685,10782129824375028,11550391775845295,12486956420429302,13653931689883765,15148270989329751,17130197475340924,19884876172271251,23973692655993930,30675566697196423,43671679318140041,79679402913020465]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1751 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab451 FermatRank62Midwindow.lab451) : False:=by
  exact _c.finish FermatRank62Midwindow.lab451 FermatRank62Midwindow.lab451 h 3000000000000001 42 1828812778904055227714184040904152542550787389176964914697977888496890858122275781627827287285732875436032 914406389452032060618945955618796679361767273376250291495593244598080184576569201532875478643715229722023 [8636637089750767,9051430835802795,9532122327321084,10095770243736599,10765877181941352,11575749709246788,12574205638389647,13835793569899416,15480318420934262,17713328293655056,20919536751781551,25912425599769425,34762298753958701]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1749 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab451 FermatRank62Midwindow.lab994) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n1750 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1751 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1754 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1223 FermatRank62Midwindow.lab1223) : False:=by
  exact _c.finish FermatRank62Midwindow.lab1223 FermatRank62Midwindow.lab1223 h 3000000000000001 41 2127386372259637582676894758852380516031399496061624064058192367026197541538873979602981810065344862372724855537664 1063693186129825587399186671358635725518416511812370629463720544728650562862233711505993584222885138692827513185241 [6417161691798921,6605255234738097,6815261713090484,7051247272278716,7318350399238112,7623160377570881,7974268194294557,8383089111317739,8865127188476682,9441986032124939,10144695571614163,11019482792853960]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1755 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab260 FermatRank64Midwindow.lab260) : False:=by
  exact _c.finish FermatRank64Midwindow.lab260 FermatRank64Midwindow.lab260 h 3000000000000001 42 1744091776756339290346321144966270964194095029046025194833734405991450174448276311519458091054661632 872045888378175931704787831586641482853942489609960420649014861459615643322059287433545542178826791 [5826094495901249,5963105051715342,6114077159361006,6281259437535799,6467410776544185,6675953786480707,6911187162586124,7178585163906130,7485228954675210,7840442909791096,8256759284110076,8751427541964235,9348864387810237]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1753 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab260 FermatRank62Midwindow.lab1223) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n1754 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1755 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1757 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab382 FermatRank64Midwindow.lab382) : False:=by
  exact _c.finish FermatRank64Midwindow.lab382 FermatRank64Midwindow.lab382 h 3000000000000001 42 4155051508319604653665810075883555695373827140745359500113656966848042073318113241412073847783876684321728233472 2077525754159818107502402881574085602100808975220070927366847030652592568592725875786506689244458695275922106457 [5529301636197093,5645390210974231,5772647759937060,5912767604848263,6067803584799004,6240271395216700,6433286145919158,6650752197141905,6897630020193809,7180319188093681,7507221065917818,7889587913725946,8342844251718155]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1758 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab276 FermatRank62Midwindow.lab276) : False:=by
  exact _c.finish FermatRank62Midwindow.lab276 FermatRank62Midwindow.lab276 h 3000000000000001 43 3406429251477225176457658486262247976941591853605517958659637511702051121969289670936441584091136 1703214625738626922013666508670045522827857349350932439237759831214227988168283669607625197200807 [5109482927101941,5196482055491228,5290965889909125,5393943732434936,5506614896698910,5630415630864984,5767080668106851,5918725015991958,6087954199009698,6278015213115446,6493006883237837,6738178809942161,7020365717055506,7348634590090714]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1756 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab276 FermatRank64Midwindow.lab382) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n1757 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1758 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1752 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab276 FermatRank62Midwindow.lab1223) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828652498124287∈X
  · exact n1753 _c _card _cover (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1756 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1748 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab276 FermatRank62Midwindow.lab1286) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n1749 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1752 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1763 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab747 FermatRank64Midwindow.lab747) : False:=by
  exact _c.finish FermatRank64Midwindow.lab747 FermatRank64Midwindow.lab747 h 3000000000000001 40 1115363146339260868946503799329196875989070378991156757296941559723431056658333161018088127235539527203671169060130783232 557681573169633804872950237446703581328331839968163189292004088108636118940380760197798550220376034487630749034139504779 [6618580857868838,6829813616990668,7067236408497289,7336041966893814,7642892934606111,7996481580629066,8408366361495673,8894259427111910,9476076658090945,10185334820290098,11069055605512497]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1764 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab243 FermatRank68Midwindow.lab243) : False:=by
  exact _c.finish FermatRank68Midwindow.lab243 FermatRank68Midwindow.lab243 h 3000000000000001 41 557681573169630434473251899664598437994535189495578378648470779861715528329166580509044063617769763601835584530065391616 278840786584817095583487577633143955316446237847499179517048381582462995476586205703778252227338829993766407206736408921 [6086454255882199,6247133350179917,6425460944391998,6624513689288920,6848127489576911,7101147113800477,7389781207820176,7722118570418019,8108898151709063,8564691226468033,9109778363390931,9773249333595679]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1762 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab243 FermatRank64Midwindow.lab747) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n1763 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1764 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1766 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab366 FermatRank68Midwindow.lab366) : False:=by
  exact _c.finish FermatRank68Midwindow.lab366 FermatRank68Midwindow.lab366 h 3000000000000001 41 914406389452027613857092020452076271275393694588482457348988944248445429061137890813913643642866437718016 457203194726016944906121466185060415948943267243522674458311664198928183564926940475774043803550543354229 [5973698196693752,6125492923873610,6293618216183379,6480859233986700,6690672654630415,6927402036709244,7196581749275421,7505375083561095,7863221150722673,8282816663048675,8781653951478772,9384521220325802]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1767 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab196 FermatRank64Midwindow.lab196) : False:=by
  exact _c.finish FermatRank64Midwindow.lab196 FermatRank64Midwindow.lab196 h 3000000000000001 42 457203194726013806928546010226038135637696847294241228674494472124222714530568945406956821821433218859008 228601597363008630800467921205380882406797395938214697776307605832023525978224983576295277298770471394471 [5558424073729756,5676496307946738,5805993986861705,5948659830575205,6106609966624104,6282439601588135,6479366730757112,6701430879821089,6953773140950342,7243039136892751,7577972838257725,7970315729912312,8436211681247585]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1765 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab196 FermatRank68Midwindow.lab366) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n1766 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1767 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1761 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab196 FermatRank64Midwindow.lab747) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n1762 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1765 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1770 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab286 FermatRank66Midwindow.lab286) : False:=by
  exact _c.finish FermatRank66Midwindow.lab286 FermatRank66Midwindow.lab286 h 3000000000000001 41 35691620682856347806288121578534300031650252127717016233502129911149793813066661152578820071537264870517477409924185063424 17845810341428300644203336037565716442714034060769436931654473606802337472708317791732904702906236931279527075468846566353 [5773016480867083,5909577785825925,6060286109237783,6227459871884841,6413953359153384,6623321036001613,6860046273829328,7129866006284837,7440241780083912,7801060474324065,8225706885069010,8732760751570594]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1771 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab114 FermatRank66Midwindow.lab114) : False:=by
  exact _c.finish FermatRank66Midwindow.lab114 FermatRank66Midwindow.lab114 h 3000000000000001 42 29261004462464883643426944654466440680812598226831438635167646215950253729956412506045236596571726006976512 14630502231232557722135278998557196540804797009820478681591210028975983229953827545398169194880205258707503 [5301802048112972,5402911252890830,5513311232909559,5634344229858118,5767624118602241,5915108782850648,6079196934483913,6262859582361145,6469821535227653,6704816658787384,6973954392224211,7285258533601573,7649480787166300]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1769 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab114 FermatRank66Midwindow.lab286) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n1770 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1771 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1773 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab211 FermatRank66Midwindow.lab433) : False:=by
  exact _c.finish FermatRank68Midwindow.lab211 FermatRank66Midwindow.lab433 h 2887385612654527 42 4356887290387737769322280466129675296832306167934206083191177967669652565071613910226906747013826278139340504141135872 2178443645193886577168066370724439723601616199799487103587039504990256777260764507137001612981566058544284942078669703 [5171377548705408,5273113163282654,5384334496995240,5506433079563696,5641086612525531,5790336521441558,5956692173205899,6143273105126609,6354006487638282,6593906576924864,6869478827927338,7189318756396923,7565024607746313]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1774 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab405 FermatRank68Midwindow.lab452) : False:=by
  exact _c.finish FermatRank62Midwindow.lab405 FermatRank68Midwindow.lab452 h 2887385612654527 43 3571899958796982866629265704890922934669506619486259599019488063470489957270069885991850170479947022336 1785949979398507402306892948680329931808194691961886084926649635133924956013656330102435844474694303353 [4809060450610614,4886492918084525,4970427553727939,5061719252441157,5161379645257375,5270614744751657,5390873988116214,5523914917783027,5671889643175208,5837462149651388,6023970106061340,6235652192795808,6477974143439608,6758107410618899]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1772 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab405 FermatRank66Midwindow.lab433) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n1773 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1774 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1768 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab405 FermatRank64Midwindow.lab856) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980756872896511∈X
  · exact n1769 _c _card _cover (admitChoice h (req 980756872896511 hp) (FermatRank60Midwindow.kill980756872896511 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1772 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1760 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab405 FermatRank62Midwindow.lab1921) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n1761 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1768 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1777 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab103 FermatRank66Midwindow.lab387) : False:=by
  exact _c.finish FermatRank68Midwindow.lab103 FermatRank66Midwindow.lab387 h 1219767446077951 42 436022944189084822586580286241567741048523757261506298708433601497862543612069077879864522763665408 218011472094544570051719030023169066059445782389906598965424121428597325655645948290873294980800807 [4241550006450759,4514318705084224,4841217915018290,5240135738784748,5737817763036120,6376123946458810,7224461910211488,8406910460826834,10169248382464428,13076635719420515,18782027088584749,35070727533728292,468021272580895416]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1778 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab49 FermatRank68Midwindow.lab392) : False:=by
  exact _c.finish FermatRank66Midwindow.lab49 FermatRank68Midwindow.lab392 h 1219767446077951 43 851607312869306294114414621565561994235397963401379489664909377925512780492322417734110396022784 425803656434657877232951924290982524827165737697127557582761535059434645961336524986393185590439 [3870798510507841,4082033087087221,4329844522896350,4624633647276681,4981157577702459,5421077204330038,5977529118449558,6703885454617105,7691983532480872,9114393658125715,11338121925996067,15305830585685296,24392582828211525,66511514111758897]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1776 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab49 FermatRank66Midwindow.lab387) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828652498124287∈X
  · exact n1777 _c _card _cover (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1778 _c _card _cover (exclude h req hp (by decide +kernel))

end FermatRank70Midwindow
#print axioms FermatRank70Midwindow.n1776
