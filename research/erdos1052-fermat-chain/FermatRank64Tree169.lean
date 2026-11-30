import BinaryChildSieveSets10
import BinaryChildSieveSets19
import BinaryRank56Clash10
import BinaryRank56Clash11
import BinaryRank56Clash12
import FermatMiddleSixteen
import FermatOrdinaryCountContext
import FermatRank60Clash01
import FermatRank62Clash00
import FermatRank62Sets00
import FermatRank62Sets14
import FermatRank64NineGate
import FermatRank64Sets00
import FermatRank64Sets01
import FermatRank64Sets02
import FermatRank64Sets04
import FermatRank64Sets05
import FermatRank64Sets06
import FermatRank64Tree168

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank64Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5445 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab216 lab526) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n5446 c card cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5447 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5448 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab144 lab458) : False:=by
  exact c.finish lab144 lab458 h 1219767446077951 33 1445293338379357083099136981863105786720927861933525849006441198555230437336450616213194719927068075260609470398464 722646669189679937356788424883102130759323167929311073700959305821990746080015677223607386472941736199498954493413 [17084981179842209,28784935724869775,106213782592312299]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5444 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab144 lab526) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:802455168387583∈X
  · exact n5445 c card cover (admitChoice h (req 802455168387583 hp) (FermatRank62Midwindow.kill802455168387583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5448 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5450 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab204 lab515) : False:=by
  exact c.finish lab204 lab515 h 1219767446077951 33 5781173353517428332396547927452423146883711447734103396025764794220921749345802464852778879708272301042437881593856 2890586676758720886818881370985838239246558819332691684995288519378721890464174996913828896868126540964212523380641 [14193534482202818,21260002305167936,45232662176695922]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5451 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s434 lab325) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s434 lab325 h 1219767446077951 34 11291354206088727211712007670805513958757248921355670695362821863712737791691020439165583749430219337973511487488 5645677103044383767572820592258069629463231723244547828561268600747518658988421786208098395440864901478403536539 [9520668465295206,11994114557476702,16567254477419791,27885406483458945,102787531540825957]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5449 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s434 lab515) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:802455168387583∈X
  · exact n5450 c card cover (admitChoice h (req 802455168387583 hp) (FermatRank62Midwindow.kill802455168387583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5451 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5443 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s434 lab526) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:609883723038847∈X
  · exact n5444 c card cover (admitChoice h (req 609883723038847 hp) (FermatRank60Midwindow.kill609883723038847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5449 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5441 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s434 lab530) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369817919487∈X
  · exact n5442 c card cover (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5443 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5439 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s434 FermatWindowSuccessorSieve.s763) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369549481983∈X
  · exact n5440 c card cover (admitChoice h (req 70369549481983 hp) (FermatRank56Midwindow.kill70369549481983 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5441 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5454 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab6 FermatWindowSuccessorSieve.s762) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5457 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab170 lab535) : False:=by
  exact c.finish lab170 lab535 h 6432697439064281 32 180661667297419635387392122732888223340115982741690731125805149819403804667056327026649339990883509407576183799808 90330833648709831736146293853923514058413354856690957333702549459477101956829914594054864811187624040960900281717 [205846318050057004,2144171284250495708779922428644439]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5459 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab213 lab524) : False:=by
  exact c.finish lab213 lab524 h 1821702492911030 32 722646669189678541549568490931552893360463930966762924503220599277615218668225308106597359963534037630304735199232 361323334594839469118551134347120260523175482990154115251733335057503925386553874227822157091194635872316379062769 [58294479773152978,247957726262587901520274878508675]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5460 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab114 lab437) : False:=by
  exact c.finish lab114 lab437 h 1219767446077951 33 1411419275761090901464000958850689244844656115169458836920352732964092223961377554895697968678777417246688935936 705709637880546717560256798589076609236761008915524412333319507317898585891389866216727772293899093409800451851 [18383248032155335,32810949337366651,199413620610550429]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5458 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab114 lab524) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:802455168387583∈X
  · exact n5459 c card cover (admitChoice h (req 802455168387583 hp) (FermatRank62Midwindow.kill802455168387583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5460 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5456 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab114 lab535) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:609883723038847∈X
  · exact n5457 c card cover (admitChoice h (req 609883723038847 hp) (FermatRank60Midwindow.kill609883723038847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5458 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5463 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab218 lab528) : False:=by
  exact c.finish lab218 lab528 h 1458540785570668 32 11562346707034856664793095854904846293767422895468206792051529588441843498691604929705557759416544602084875763187712 5781173353517432296065860922008599047687320909502597605868301926794664205002977356155207386798637300699133877808343 [46673305138261395,166214131409529526958278845080014]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5464 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab149 lab463) : False:=by
  exact c.finish lab149 lab463 h 1219767446077951 33 22582708412177454423424015341611027917514497842711341390725643727425475583382040878331167498860438675947022974976 11291354206088749024263020442377685842802498361849271928736088295861171626792978628707100086685123033275128214797 [17082581885207158,28777913025323700,106115148721787506]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5462 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab149 lab528) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:802455168387583∈X
  · exact n5463 c card cover (admitChoice h (req 802455168387583 hp) (FermatRank62Midwindow.kill802455168387583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5464 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5466 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab206 lab517) : False:=by
  exact c.finish lab206 lab517 h 1219767446077951 33 90330833648709817693696061366444111670057991370845365562902574909701902333528163513324669995441754703788091899904 45165416824355013868797826635970587508229180658051595813668542196353997890732264559222524270664085535392156124329 [14191878536815677,21256171166474620,45214764352667988]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5467 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab14 lab334) : False:=by
  exact c.finish FermatRank62Midwindow.lab14 lab334 h 1219767446077951 34 176427409470136362683000119856336155605582014396182354615044091620511527995172194361962246084847177155836116992 88213704735068496392256581938244994775104813943407964978299896748291445702174891182345877052941883991076959091 [9519945275175983,11992932035741324,16564927888682772,27878603243273690,102692079408060254]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5465 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab14 lab517) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:802455168387583∈X
  · exact n5466 c card cover (admitChoice h (req 802455168387583 hp) (FermatRank62Midwindow.kill802455168387583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5467 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5461 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab14 lab528) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:609883723038847∈X
  · exact n5462 c card cover (admitChoice h (req 609883723038847 hp) (FermatRank60Midwindow.kill609883723038847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5465 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5455 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab14 lab535) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:562956395855863∈X
  · exact n5456 c card cover (admitChoice h (req 562956395855863 hp) (FermatRank60Midwindow.kill562956395855863 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5461 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5453 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab14 FermatWindowSuccessorSieve.s762) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369817919487∈X
  · exact n5454 c card cover (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5455 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5472 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1126 FermatRank62Midwindow.lab1126) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5473 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab221 lab221) : False:=by
  exact c.finish lab221 lab221 h 3000000000000001 32 397285269773454357949602921469915384541156786464515617472213729745417324395889537726867381356531329839575336428258240151683072 198642634886727315178288370181850637191464436422640407199422866167761575258481644912115876222324765909901399931210833203219241 [46669615151639640,87983789756441441]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5471 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab221 FermatRank62Midwindow.lab1126) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n5472 c card cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5473 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5475 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab469 lab469) : False:=by
  exact c.finish lab469 lab469 h 3000000000000001 32 946475857179602738560814973332782619867768631576448902675150465841593602819614151567441508950876956501770953248714633678766991545269747712 473237928589801895529547377054723226102009485470479809275980365478554947079995215476755165460624990811293588062961039042063179375435870989 [28776510148839201,39810718690259010,67362532335384841]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5476 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab153 lab153) : False:=by
  exact c.finish lab153 lab153 h 3000000000000001 33 775947792526278042870318205995928485431946848563507065375417440909018211710721753372787854211975253592920578961441875296256 387973896263139770941172805139847833558720181647431843656845229359941620057105874140277478323123095628613636271462664925939 [17082102535032701,20018602699909922,24502445562282581,32194143553118607]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5474 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab153 lab469) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n5475 c card cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5476 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5470 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab153 FermatRank62Midwindow.lab1126) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:802455168387583∈X
  · exact n5471 c card cover (admitChoice h (req 802455168387583 hp) (FermatRank62Midwindow.kill802455168387583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5474 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5479 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab519 lab519) : False:=by
  exact c.finish lab519 lab519 h 3000000000000001 32 3785903428718410954243259893331130479471074526305795610700601863366374411278456606269766035803507826007083812994858534715067966181078990848 1892951714359208326959241362750140610346874200851468203475081540534811775688590320352320352292706675603835831503508697463878996896799189673 [21255405787628444,26446765268842100,35763984783168727]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatRank64Midwindow
#print axioms FermatRank64Midwindow.n5479
