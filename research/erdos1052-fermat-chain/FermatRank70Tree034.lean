import BinaryRank56Clash11
import BinaryRank56Clash12
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank58Clash00
import FermatRank58Sets01
import FermatRank60Clash03
import FermatRank60Sets02
import FermatRank60Sets05
import FermatRank60Sets06
import FermatRank60Sets09
import FermatRank60Sets15
import FermatRank60Sets16
import FermatRank62Sets12
import FermatRank64NineGate
import FermatRank64Sets09
import FermatRank66Sets02
import FermatRank66Sets05
import FermatRank70Links0030
import FermatRank70Sets01
import FermatRank70Sets04
import FermatRank70Sets05
import FermatRank70Tree033

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank70Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1137 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab791 FermatRank64Midwindow.lab791) : False:=by
  exact _c.completeState row1137 (by simpa only [same1137] using h) (close1137)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1138 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab227 FermatRank60Midwindow.lab227) : False:=by
  exact _c.finish FermatRank60Midwindow.lab227 FermatRank60Midwindow.lab227 h 3000000000000001 43 1445293338379357083099136981863105786720927861933525849006441198555230437336450616213194719927068075260609470398464 722646669189681744525516426712831983308512418906495936135755107403894427895816941003130860714434113450446495076739 [9701542340704250,10246522536106618,10887986257987298,11654044088130203,12584901271445176,13740146419575256,15212033511992205,17151419740190859,19823084384696171,23738293323170318,30028619854895561,41796285647831688,71711959442367069,303178506840023808]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1136 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab227 FermatRank64Midwindow.lab791) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1899534375366751∈X
  · exact n1137 _c _card _cover (admitChoice h (req 1899534375366751 hp) (FermatRank58Midwindow.kill1899534375366751 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1138 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1132 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab227 FermatRank60Midwindow.lab1214) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n1133 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1136 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1142 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab732 FermatRank60Midwindow.lab732) : False:=by
  exact _c.completeState row1142 (by simpa only [same1142] using h) (close1142)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1143 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab481 FermatRank60Midwindow.lab481) : False:=by
  exact _c.completeState row1143 (by simpa only [same1143] using h) (close1143)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1141 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab481 FermatRank60Midwindow.lab732) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n1142 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1143 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1146 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab415 lab415) : False:=by
  exact _c.finish lab415 lab415 h 3000000000000001 41 14788459614445476666406373997783990764676367223618470121295666219414862585826096574531335049906129414801004869412450751286409193926426624 7394229807222779201297313877439082322349342723092896765364559849176964027923366995132680640361803780074213824660142134099436706891114583 [7418095425613359,7701650655018432,8024099480474016,8394033326754990,8822775157701925,9325558787708965,9923376921920408,10645986502956115,11537015435307172,12663110998347828,14131428914067094,16125924240218456]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1147 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab180 lab444) : False:=by
  exact _c.finish FermatRank66Midwindow.lab180 lab444 h 2325376196328721 42 462139362951421145825199187430749711396136475738077191290489569356714455807065517954104220309566544212531402169139085977700287310200832 231069681475711971685973998570448703720898794932151835572054420303907910006829509654021526831727743145670008968424447077257088338436763 [6938169398676979,7290921259825905,7702092213926168,8187504567364665,8769261441220997,9479206667150614,10364954996061220,11501035112081657,13011035203798536,15115922265917911,18253478549989578,23430663934360735,33594074880832427]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1145 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab180 FermatRank60Midwindow.lab1261) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1899534375366751∈X
  · exact n1146 _c _card _cover (admitChoice h (req 1899534375366751 hp) (FermatRank58Midwindow.kill1899534375366751 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1147 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1148 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab452 FermatRank66Midwindow.lab403) : False:=by
  exact _c.finish FermatRank60Midwindow.lab452 FermatRank66Midwindow.lab403 h 1899534375366751 43 378874976896118183191940164973522003354170913438702200161944521554062327765126510336591716660561333521117209008134946816 189437488448060393656348853586753826380572012258769420088680646129143509672266367347828605052472564145825482311398893413 [6256093907837600,6617452194107374,7044178807532129,7555774910053238,8180355187783625,8959993837267339,9960616415574344,11291691962649713,13149293632346221,15922857437304079,20511541297884910,29563781023819371,55759334466654704,1016400580926826886]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1144 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab452 FermatRank60Midwindow.lab1261) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n1145 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1148 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1140 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab452 FermatRank60Midwindow.lab1282) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:323137607512171∈X
  · exact n1141 _c _card _cover (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1144 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1151 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab722 FermatRank60Midwindow.lab722) : False:=by
  exact _c.finish FermatRank60Midwindow.lab722 FermatRank60Midwindow.lab722 h 3000000000000001 42 225657429022694286956981414159007697073881299871551728886401764355085755066779649631367089498252143025820482551745088977519748579328 112828714511347878166455521467021393137111845375350170849313165808997758670670257546839912600184974189901452337366818251267105955563 [6450093422550931,6636236812613432,6843611754212612,7076070451309089,7338457010781440,7636948663672312,7979548252623332,8376812460731809,8842958846160993,9397603390217385,10068591461786542,10896819008031771,11944892985556767]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1152 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab473 FermatRank60Midwindow.lab473) : False:=by
  exact _c.finish FermatRank60Midwindow.lab473 FermatRank60Midwindow.lab473 h 3000000000000001 43 185000370151109228818492461680395242078768455639721647590498314120535424163513601630398715546602071188192505588875264 92500185075555292561587933095693596797605823144242201172334240165820208580566107736389124731588963498169437982952213 [5865213040870413,6001690191699956,6151819094438895,6317755960011984,6502136314809148,6708216024882167,6940065223769642,7202839842047739,7503169555867147,7849724870153501,8254067883215790,8731967354403937,9305503279276077,10006575437444157]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1150 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab473 FermatRank60Midwindow.lab722) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n1151 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1152 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1154 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab141 FermatRank60Midwindow.lab1253) : False:=by
  exact _c.finish lab141 FermatRank60Midwindow.lab1253 h 1899534375366751 43 860801642670149255218355334234889059134081892181331648101079406881173058984923209909543805400964886345959086286163117695041536 430400821335078762121420214815232526595891213117861883150721918714751538154656459670116990002289308178073894214771103727821467 [4476280207119226,4625680257559335,4793471074773050,4983271157804980,5199714918009720,5448836120644168,5738639176160480,6079975193632208,6487930981615356,6984119286686317,7600635207542791,8387288107698734,9425779177221298,10860090293679207]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1156 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab394 lab394) : False:=by
  exact _c.finish lab394 lab394 h 3000000000000001 43 22582708412177454423424015341611027917514497842711341390725643727425475583382040878331167498860438675947022974976 11291354206088838991308673485028025230919688269640577991860532548511501689463827569699176372866668860440149174697 [4343621245238489,4390439401233964,4440638085466917,4494597150751952,4552755573904322,4615623424780382,4683796865618271,4757977115185235,4838994656776827,4927840463460677,5025706734163783,5134040701055437,5254616678037992,5389633996903994]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1158 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab421 lab421) : False:=by
  exact _c.finish lab421 lab421 h 3000000000000001 43 1411419275761090901464000958850689244844656115169458836920352732964092223961377554895697968678777417246688935936 705709637880552504992041178622399499068127152871865552555673924110729891526345202219548678012406030406224012237 [4301728920366820,4346634795121439,4394749614197247,4446430086258614,4502087823687330,4562200328624603,4627324726904082,4698115086629199,4775344462588945,4859933242696524,4952986003489458,5055840011599198,5170129903214176,5297875207791113]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1159 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab190 FermatRank60Midwindow.lab190) : False:=by
  exact _c.completeState row1159 (by simpa only [same1159] using h) (close1159)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1157 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab190 lab421) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:2325376196328721∈X
  · exact n1158 _c _card _cover (admitChoice h (req 2325376196328721 hp) (FermatRank60Midwindow.kill2325376196328721 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1159 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1155 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab190 lab455) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1899534375366751∈X
  · exact n1156 _c _card _cover (admitChoice h (req 1899534375366751 hp) (FermatRank58Midwindow.kill1899534375366751 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1157 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1153 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab190 FermatRank60Midwindow.lab1253) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n1154 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1155 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1149 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab190 FermatRank60Midwindow.lab1266) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:323137607512171∈X
  · exact n1150 _c _card _cover (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1153 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1139 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab190 FermatRank60Midwindow.lab1282) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n1140 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1149 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1131 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab190 FermatRank58Midwindow.lab78) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:166840907614207∈X
  · exact n1132 _c _card _cover (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1139 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1162 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab147 FermatRank60Midwindow.lab1210) : False:=by
  exact _c.finish lab147 FermatRank60Midwindow.lab1210 h 1899534375366751 43 142770839651956191029478645823929810408966286380026616266054586823476100639616052810770413124192664090619062454774707257344 71385419825978821581862605045632315871682223691651120018849886377289811483482611259130115587744603664796066487849301427309 [4227671180925129,4354750634907215,4496504115999790,4655629002060760,4835526932244229,5040549702722799,5276355923552269,5550441367489612,5872950414372417,6257959250662918,6725585134377472,7305616705249320,8044119827143778,9016314478092307]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1164 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab397 lab397) : False:=by
  exact _c.finish lab397 lab397 h 3000000000000001 43 3745522872866232498188550697447421489161057479343295220131639936676530736108778530234280179326365332725039104 1872761436433135846546226936827255848269710493600481114521391891710679506320299140845515778652807762525977519 [4109143472608391,4145636373589138,4184612341949358,4226333734474821,4271101217434620,4319261023978451,4371213926325048,4427426414823053,4488444744246008,4554912743596053,4627594620850157,4707404477154134,4795444952222640,4893058476019294]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1165 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab221 FermatRank60Midwindow.lab221) : False:=by
  exact _c.completeState row1165 (by simpa only [same1165] using h) (close1165)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1163 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab221 lab397) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1899534375366751∈X
  · exact n1164 _c _card _cover (admitChoice h (req 1899534375366751 hp) (FermatRank58Midwindow.kill1899534375366751 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1165 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1161 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab221 FermatRank60Midwindow.lab1210) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n1162 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1163 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1169 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1002 FermatRank62Midwindow.lab1002) : False:=by
  exact _c.finish FermatRank62Midwindow.lab1002 FermatRank62Midwindow.lab1002 h 3000000000000001 42 9811287100117748695956394618506851631520728754933259934345115160176391049831794347144076921321778972204100743173054125335698449891328 4905643550058921037150813586881565771281868261486695617882954803074707479118402944733121030190070229628394645085451307520975181100667 [4412950959654451,4464233422240434,4519378632587042,4578840101062139,4643145222752815,4712910962695265,4788863714128450,4871864685132034,4962942696583689,5063337044789868,5174554226304534,5298444053281978,5437303359647212]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatRank70Midwindow
#print axioms FermatRank70Midwindow.n1169
