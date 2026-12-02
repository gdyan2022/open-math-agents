import BinaryChildSieveSets13
import BinaryChildSieveSets25
import BinaryRank56Clash12
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank60Clash00
import FermatRank60Clash01
import FermatRank60Clash02
import FermatRank60Clash03
import FermatRank62Sets01
import FermatRank62Sets03
import FermatRank62Sets04
import FermatRank62Sets05
import FermatRank62Sets09
import FermatRank62Sets10
import FermatRank62Sets11
import FermatRank62Sets12
import FermatRank62Sets20
import FermatRank64NineGate
import FermatRank66Sets00
import FermatRank66Sets03
import FermatRank66Sets04
import FermatRank68Sets01
import FermatRank68Sets02
import FermatRank68Sets03
import FermatRank68Sets04
import FermatRank70Links0098
import FermatRank70Sets00
import FermatRank70Tree112

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank70Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3640 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s535 FermatWindowSuccessorSieve.s1037) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:180458904744991∈X
  · exact n3641 _c _card _cover (admitChoice h (req 180458904744991 hp) (FermatRank60Midwindow.kill180458904744991 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3648 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3668 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab957 FermatRank62Midwindow.lab957) : False:=by
  exact _c.completeState row3668 (by simpa only [same3668] using h) (close3668)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3669 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab401 FermatRank62Midwindow.lab401) : False:=by
  exact _c.completeState row3669 (by simpa only [same3669] using h) (close3669)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3667 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab401 FermatRank62Midwindow.lab957) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n3668 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3669 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3671 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab783 FermatRank62Midwindow.lab783) : False:=by
  exact _c.finish FermatRank62Midwindow.lab783 FermatRank62Midwindow.lab783 h 3000000000000001 40 22290504348349991568102203318885504429075055734247852740575639709929647643544634366030104086394738150916191542374711516391469554309101780992 11145252174175048214567867572252373354619945030311140408517168767180415096717972051804682892983611531012408844828359481574747286052124296697 [8502874174546397,8922528460323930,9411473362452945,9988414377923180,10679455689882118,11522159636349692,12572608420729825,13918422663026421,15704558113191939,18189375015654566,21882503344297300]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3672 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab132 FermatRank62Midwindow.lab132) : False:=by
  exact _c.finish FermatRank62Midwindow.lab132 FermatRank62Midwindow.lab132 h 3000000000000001 41 18274388630409034892036754874159393915423926356985860100742414749898625290054295093410610398658888498586749351673447785168896 9137194315204567920976763220031299052110696548217322650113651458510400229090576863572766095850742061101659906427297773783047 [7421996548468798,7705960989279020,8028898449895166,8399423427569895,8828891192850452,9332581978998008,9931557219691387,10655679285180699,11548744804029666,12677685399739515,14150167909186821,16151145513665475]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3670 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab132 FermatRank62Midwindow.lab783) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n3671 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3672 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3666 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab132 FermatRank62Midwindow.lab957) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n3667 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3670 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3676 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab992 FermatRank62Midwindow.lab992) : False:=by
  exact _c.completeState row3676 (by simpa only [same3676] using h) (close3676)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3677 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab449 FermatRank62Midwindow.lab449) : False:=by
  exact _c.finish FermatRank62Midwindow.lab449 FermatRank62Midwindow.lab449 h 3000000000000001 40 156975803044002071928441506028966384715854307358333380534239873341765229872283422981063673523274896722281261368773322217728084312850432 78487901522001305521175834411870757691738276566649719059633398657043046617935371364547857961311106872499255316815255340815979342558823 [11646948823605835,12576415685271989,13729766101495464,15198967609955136,17134350861606464,19799636689201836,23703689325026975,29971594101275676,41682449366480828,71366763520639293,296904659780584501]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3675 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab449 FermatRank62Midwindow.lab992) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n3676 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3677 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3679 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab867 FermatRank62Midwindow.lab867) : False:=by
  exact _c.finish FermatRank62Midwindow.lab867 FermatRank62Midwindow.lab867 h 3000000000000001 40 356648069573599865089635253102168070865200891747965643849210235358874362296714149856481665382315810414659064677995384262263512868945628495872 178324034786801032316916731623057237533732088145342219735569437057443634508659516458761358035150793066950128018143911139977130095157710837657 [6485854112207805,6685025246795452,6908335698209849,7160457048648880,7447349432348561,7776738713322043,8158822675366684,8607345601249975,9141286791677882,9787615314851211,10585988872565305]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3680 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab249 FermatRank62Midwindow.lab249) : False:=by
  exact _c.finish FermatRank62Midwindow.lab249 FermatRank62Midwindow.lab249 h 3000000000000001 41 292390218086544558272588077986550302646782821711773761611878635998378004640868721494569766378542215977387989626775164562702336 146195109043273300615603193075190787662919716137620191040026990149466975198744905899910361991532343649174738098681058856892007 [5867959749217063,6011635829090243,6170466583316919,6346983234635194,6544313946909938,6766370821661599,7018111886741399,7305915677192959,7638129215933497,8025890871506716,8484403632436168,9034975315068768]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3678 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab249 FermatRank62Midwindow.lab867) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n3679 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3680 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3674 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab249 FermatRank62Midwindow.lab992) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n3675 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3678 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3685 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab381 FermatRank66Midwindow.lab381) : False:=by
  exact _c.finish FermatRank66Midwindow.lab381 FermatRank66Midwindow.lab381 h 3000000000000001 38 95736987187509005346874720040155900691340515907971794678996344768426763089827670118376990402541358904668555111371184140335929669137288024495994437632 47868493593754723584792960381496295051227100885028945710624916400856559946945339407233272192915221866998435104879147422434828167898012444063571951179 [8234084443596178,8641568206836520,9117855265936951,9681978536146999,10360704046521800,11192902454492576,12237264021560450,13586776276004862,15398063540278599]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3686 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab242 FermatRank68Midwindow.lab242) : False:=by
  exact _c.finish FermatRank68Midwindow.lab242 FermatRank68Midwindow.lab242 h 3000000000000001 39 47868493593754502673437360020077950345670257953985897339498172384213381544913835059188495201270679452334277555685592070167964834568644012247997218816 23934246796877378371134192454862725884877413230136311452793809921836018257914299812564402129491867281468158668592090052280957050932396517622205882521 [7347895617993176,7639252389839918,7972461968584637,8357240297682303,8806562904100603,9338156981777639,9976895678776682,10758802363334612,11738087304392083,13000282941314343]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3684 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab242 FermatRank66Midwindow.lab381) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n3685 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3686 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3688 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab365 FermatRank68Midwindow.lab365) : False:=by
  exact _c.finish FermatRank68Midwindow.lab365 FermatRank68Midwindow.lab365 h 3000000000000001 39 78487901522001035964220753014483192357927153679166690267119936670882614936141711490531836761637448361140630684386661108864042156425216 39243950761000731264820288029454664409073826306787033137613807395173281290115843079638519971629345809487980030649014296669224974920629 [7175987590901972,7448849913764894,7759863124506214,8117629856083649,8533549350707893,9023054418542475,9607568648865711,10317725744232201,11198914857806791,12321381011640543]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3689 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab65 FermatRank66Midwindow.lab65) : False:=by
  exact _c.finish FermatRank66Midwindow.lab65 FermatRank66Midwindow.lab65 h 3000000000000001 40 39243950761000517982110376507241596178963576839583345133559968335441307468070855745265918380818724180570315342193330554432021078212608 19621975380500379224130242441281343522867793621363169313681560173942555735985188483533787228169659672361108026711404233107215077748071 [6527979217584506,6730941805662697,6958682502694597,7216033732194526,7509171899116008,7846119534567201,8237490758905932,8697629700104762,9246406804573384,9912163878771266,10736767145888947]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3687 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab65 FermatRank68Midwindow.lab365) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n3688 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3689 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3683 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab65 FermatRank66Midwindow.lab381) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n3684 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3687 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3692 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab285 FermatRank66Midwindow.lab285) : False:=by
  exact _c.finish FermatRank66Midwindow.lab285 FermatRank66Midwindow.lab285 h 3000000000000001 39 3063583590000288171099991041284988822122896509055097429727883032589656418874485443788063692881323484949393763563877892490749749412393216783871822004224 1531791795000152775984407696908827368324926814532672575522176798480003791775433774004397913919865408840529783149211725520370414210876136569605406331153 [6874211020027230,7116044875062086,7390080019106610,7703206818523706,8064432473743059,8485761555983892,8983555959185183,9580709183432555,10310266904995389,11221756156637560]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3693 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab122 FermatRank68Midwindow.lab122) : False:=by
  exact _c.finish FermatRank68Midwindow.lab122 FermatRank68Midwindow.lab122 h 3000000000000001 40 2511612848704033150855064096463462155453668917733334088547837973468243677956534767697018776372398347556500181900373155483649349005606912 1255806424352024729638294525535970626129394478244880251172492873711975421728636278021498359788011255218147966373667159988771077124312303 [6160284353359060,6331298925413970,6521880807209901,6735592091091055,6976915329278695,7251571380561688,7566978735760490,7932933679460427,8362645948730156,8874367347705600,9494051172187179]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3691 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab122 FermatRank66Midwindow.lab285) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n3692 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3693 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3695 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab208 FermatRank68Midwindow.lab208) : False:=by
  exact _c.finish FermatRank68Midwindow.lab208 FermatRank68Midwindow.lab208 h 3000000000000001 40 373972606201207052136229375156858987075548890265514822964829471751667043319639336399910118759927183221361543403793688048187225270067531345687478272 186986303100604777567262632680405332839102646917031161310597760661339803334355937737968235902815468573484694538258771362562835819524821162523794503 [5976394100071958,6132397797716553,6305659498833178,6499210646662524,6716836821837223,6963327804566118,7244834204998898,7569387698044946,7947679674423185,8394261582072783,8929459827590960]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3696 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab357 FermatRank62Midwindow.lab357) : False:=by
  exact _c.finish FermatRank62Midwindow.lab357 FermatRank62Midwindow.lab357 h 3000000000000001 41 306593365320316546735237316462824970148152944059244883855937252620635214594303560509889987350146282660705588610885394956500164673536 153296682660159425059144056987416923121324644978925584401803696301987389983122831023147200881872134434338625386603112520722033268153 [5457332845173443,5571423188468309,5696623441576355,5834639454974875,5987545146050901,6157887430332546,6348829220747069,6564347644340292,6809514062604391,7090898191532938,7417165603958012,7799985932542253]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3694 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab357 FermatRank68Midwindow.lab208) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n3695 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3696 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3690 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab357 FermatRank66Midwindow.lab285) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980756872896511∈X
  · exact n3691 _c _card _cover (admitChoice h (req 980756872896511 hp) (FermatRank60Midwindow.kill980756872896511 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3694 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3682 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab357 FermatRank62Midwindow.lab1668) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n3683 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3690 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3698 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab41 FermatRank66Midwindow.lab362) : False:=by
  exact _c.finish FermatRank66Midwindow.lab41 FermatRank66Midwindow.lab362 h 1219767446077951 41 73097554521636139568147019496637575661695705427943440402969658999594501160217180373642441594635553994346997406693791140675584 36548777260818423583216119115424964883683383513359436621181686598316118040198650517732955932040282874154285044723013747092839 [4235453643673927,4514487960315862,4850424033740022,5262643491564166,5780457605771975,6450400370256052,7351056291927941,8626393690556003,10571624723013499,13902554326161224,20918993080806816,45311848429655250]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3700 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab79 FermatRank66Midwindow.lab279) : False:=by
  exact _c.finish lab79 FermatRank66Midwindow.lab279 h 1219767446077951 41 4678243489384712932361409247784804842348525147388380185790058175974048074253899543913116262056675455638207834028402633003237376 2339121744692379964827496443133655507579203545066805905247538232022364774510430289740607841696523662508457021634961352885849327 [4081255928565867,4335526946862280,4639393943732383,5008935678636265,5468023183220738,6053691004669684,6826661796027423,7893890550251927,9462908341499851,11996379039534728,16778131531757543,29188139004042420]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatRank70Midwindow
#print axioms FermatRank70Midwindow.n3700
