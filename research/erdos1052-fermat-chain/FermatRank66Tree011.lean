import BinaryRank56Clash12
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank60Clash01
import FermatRank60Sets02
import FermatRank60Sets04
import FermatRank60Sets06
import FermatRank60Sets09
import FermatRank62Sets06
import FermatRank62Sets07
import FermatRank62Sets09
import FermatRank62Sets14
import FermatRank64NineGate
import FermatRank64Sets02
import FermatRank64Sets04
import FermatRank64Sets05
import FermatRank64Sets06
import FermatRank66Tree010

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank66Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n401 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab569 FermatRank62Midwindow.lab569) : False:=by
  exact _c.finish FermatRank62Midwindow.lab569 FermatRank62Midwindow.lab569 h 3000000000000001 38 48930161715354474853125821873156221708401765241344940177555688023806680729406125770058425042435145453983905087488 24465080857677340361533569825923277170920930260070883241703241295545604527529553798806806393022493501992639320521 [9031654321567083,9550628079488968,10167316101207582,10912183414401585,11829828224957763,12988252891351104,14496534711644364,16541354694713070,19470942972896671]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n399 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab569 FermatRank62Midwindow.lab1132) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n400 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n401 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n403 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab753 FermatRank62Midwindow.lab753) : False:=by
  exact _c.finish FermatRank62Midwindow.lab753 FermatRank62Midwindow.lab753 h 3000000000000001 38 4833482648055728834340884587339265503262677262758288663661776086539350389270421226156909338260683534183946475493233000448 2416741324027875520600134585347523202595560091324053061030616886847762824936566559329734040687979177192409940308259010111 [8270973281058788,8683311127397834,9165636731331757,9737421529935880,10426098180468355,11271592662945962,12334350166479933,13710460239837374,15562474259755147]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n404 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab231 FermatRank60Midwindow.lab231) : False:=by
  exact _c.finish FermatRank60Midwindow.lab231 FermatRank60Midwindow.lab231 h 3000000000000001 39 3962626370786775517441800838324424543064589806061538191846175128540491763255692603742108385809288684109824 1981313185393398485964785930160069360101329122235644871131628916663333560759534358760848236220441233460161 [7203268151170750,7479025608558869,7793505901470028,8155481345536293,8576590410985241,9072612404489782,9665488843333028,10386657037085301,11282810260865050,12426429821185424]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n402 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab231 FermatRank62Midwindow.lab753) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n403 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n404 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n398 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab231 FermatRank62Midwindow.lab1132) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828648012613111∈X
  · exact n399 _c _card _cover (admitChoice h (req 828648012613111 hp) (FermatRank60Midwindow.kill828648012613111 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n402 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n390 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab231 FermatRank60Midwindow.lab765) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:609883723038847∈X
  · exact n391 _c _card _cover (admitChoice h (req 609883723038847 hp) (FermatRank60Midwindow.kill609883723038847 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n398 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n409 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab769 FermatRank60Midwindow.lab769) : False:=by
  exact _c.finish FermatRank60Midwindow.lab769 FermatRank60Midwindow.lab769 h 3000000000000001 36 122231640866240738800238225175800964257634819532677582212082091786838595878659902471204074907281722040222439203022024058937066651648 61115820433120557499487750868179912764929637746513342242588475319756940297665502000056005140587291402637227752690380856938638373887 [11696846999116303,12753153937711068,14101530373929089,15882546225866335,18344214944631341,21968897598991827,27835704600879180]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n410 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab235 FermatRank64Midwindow.lab235) : False:=by
  exact _c.finish FermatRank64Midwindow.lab235 FermatRank64Midwindow.lab235 h 3000000000000001 37 100208971193045964499201683196223942058806815214274437483634049072756082133823745577079654486907177889759037619175424 50104485596523177535886764972804499283656529248652396098728783741835435798477350037532397981222728457374271363124737 [9493067873689639,10100308509794257,10832847145738925,11733926059923036,12869272244005493,14343895234747302,16336589415653230,19178549926253820]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n408 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab235 FermatRank60Midwindow.lab769) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n409 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n410 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n412 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab480 FermatRank64Midwindow.lab480) : False:=by
  exact _c.finish FermatRank64Midwindow.lab480 FermatRank64Midwindow.lab480 h 3000000000000001 37 9898972463218132652730131634870815750681963034128975183179317425232589597225822671169350324757879878008722381810141184917504 4949486231609087532624439626661977091711078869419643428396962772518177165144021209469026548359802209355972863076195245632967 [8635704550313669,9111146492404581,9674198332464246,10351533505617581,11181876317799112,12223674128968948,13569486154646529,15375120904994977]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n413 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab509 FermatRank62Midwindow.lab509) : False:=by
  exact _c.finish FermatRank62Midwindow.lab509 FermatRank62Midwindow.lab509 h 3000000000000001 38 8115458807371316259720808116888421464196279922814030216900966663250927131147658452463837974137423225056919552 4057729403685678841996031820027392676708740087885179081756068753056564070471601177337614210262468214823797817 [7444607360207786,7755134644161312,8112311819892902,8527504806727434,9016098200255249,9599443608503419,10308063211382672,11187165497535212,12306686364079407]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n411 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab509 FermatRank64Midwindow.lab480) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n412 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n413 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n407 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab509 FermatRank60Midwindow.lab769) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828648012613111∈X
  · exact n408 _c _card _cover (admitChoice h (req 828648012613111 hp) (FermatRank60Midwindow.kill828648012613111 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n411 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n416 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1137 FermatRank62Midwindow.lab1137) : False:=by
  exact _c.finish FermatRank62Midwindow.lab1137 FermatRank62Midwindow.lab1137 h 3000000000000001 37 954934694267505771876861134185945033262772027599043611031891342084676530302030488056281835213138453439237806273609562960445833216 477467347133755138347335499497254718164293210746343413714292973213850192139857417800545835349295298868024169202516658702663295361 [7843288048303606,8211536536889969,8640390947518600,9146154548706127,9751554132422729,10489249281736475,11407924442337318,12583491629462966]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n417 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab228 FermatRank64Midwindow.lab228) : False:=by
  exact _c.finish FermatRank64Midwindow.lab228 FermatRank64Midwindow.lab228 h 3000000000000001 38 782882587445671597650013149970499547334428243861519042840891008380906891670498012320934800678962327263742481399808 391441293722837966328498454765271654181272124253149702731643242048136993630639238268409957292002097166278459382911 [6862627542328715,7110046099921352,7391330441151774,7713944531062346,8087719646723497,8525873741044675,9046607168082744,9675694521293863,10450882271547850]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n415 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab228 FermatRank62Midwindow.lab1137) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n416 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n417 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n419 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab368 FermatRank64Midwindow.lab368) : False:=by
  exact _c.finish FermatRank64Midwindow.lab368 FermatRank64Midwindow.lab368 h 3000000000000001 38 77335722368891661349454153397428248052202836204132618618588417384629606228326739618510549412170936546943143607891728007168 38667861184446059750650367185387148298107018898492081714188204498342551393649747458997931676537993831512845875617940380601 [6414374343241912,6617943129051528,6847324907778188,7107761753816385,7406018208165091,7750977268530958,8154540131007410,8633027060415864,9209438342582513]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n420 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab360 FermatRank60Midwindow.lab360) : False:=by
  exact _c.finish FermatRank60Midwindow.lab360 FermatRank60Midwindow.lab360 h 3000000000000001 39 63402021932588408279068813413190792689033436896984611069538802056647868212091081659873734172948618945757184 31701010966294417931872524341151955249992696423216316133183693311523866752157239095394354975934411408110151 [5782898669667074,5927599626823261,6088173819637732,6267384683500553,6468676635513845,6696398610030511,6956121833007601,7255101689187657,7602966141573075,8012771894114839]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n418 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab360 FermatRank64Midwindow.lab368) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n419 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n420 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n414 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab360 FermatRank62Midwindow.lab1137) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828648012613111∈X
  · exact n415 _c _card _cover (admitChoice h (req 828648012613111 hp) (FermatRank60Midwindow.kill828648012613111 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n418 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n406 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab360 FermatRank60Midwindow.lab769) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:609883723038847∈X
  · exact n407 _c _card _cover (admitChoice h (req 609883723038847 hp) (FermatRank60Midwindow.kill609883723038847 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n414 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n425 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab771 FermatRank60Midwindow.lab771) : False:=by
  exact _c.finish FermatRank60Midwindow.lab771 FermatRank60Midwindow.lab771 h 3000000000000001 36 1955706253859851820803811602812815428122157112522841315393313468589417534058558439539265198516507552643559027248352384942993066426368 977853126929930328981081214256025720284960630914055147918728875321470957920971278569342493155577165315236826425357396306559641808527 [7966975620887981,8362562717517063,8826614417488868,9378588336876088,10046086795914246,10869616486240605,11911127671743601]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n426 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab237 FermatRank64Midwindow.lab237) : False:=by
  exact _c.finish FermatRank64Midwindow.lab237 FermatRank64Midwindow.lab237 h 3000000000000001 37 1603343539088735431987226931139583072940909043428390999738144785164097314141179929233274471790514846236144601906806784 801671769544371995703620272563769353472598125103194999900669362415673028587538767875852343956461516559843239780971377 [6930809663730435,7192594093066702,7491735086103044,7836843158446991,8239395308207001,8715036135710058,9285658431172548,9982868444571514]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n424 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab237 FermatRank60Midwindow.lab771) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n425 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n426 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n428 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab491 FermatRank64Midwindow.lab491) : False:=by
  exact _c.finish FermatRank64Midwindow.lab491 FermatRank64Midwindow.lab491 h 3000000000000001 37 158383559411490122443682106157933052010911408546063602930869078803721433555613162738709605196126078048139558108962258958680064 79191779705745514629483636854247634189178911341188606132297689437441554149034200684574509127018104946813944994817552065845207 [6462387427823728,6676427986367899,6918675730009924,7195099879752912,7513481762989716,7884158924688615,8321168714367286,8844066136988840]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n429 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab513 FermatRank62Midwindow.lab513) : False:=by
  exact _c.finish FermatRank62Midwindow.lab513 FermatRank62Midwindow.lab513 h 3000000000000001 38 129847340917941060155532929870214743427140478765024483470415466612014834098362535239421407586198771600910712832 64923670458970955020500187983738519970025917523138353895248596110633559926647037319548570671496650447908502057 [5805722234207677,5956277737645774,6123907091364398,6311689290734042,6523491009502361,6764235692834241,7040291056184568,7360040584650354,7734749725953349]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n427 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab513 FermatRank64Midwindow.lab491) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n428 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n429 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n423 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab513 FermatRank60Midwindow.lab771) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828648012613111∈X
  · exact n424 _c _card _cover (admitChoice h (req 828648012613111 hp) (FermatRank60Midwindow.kill828648012613111 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n427 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n431 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab229 FermatRank62Midwindow.lab1148) : False:=by
  exact _c.finish FermatRank64Midwindow.lab229 FermatRank62Midwindow.lab1148 h 1219767446077951 38 12526121399130745562400210399527992757350851901784304685454256134094510266727968197134956810863397236219879702396928 6263060699565416485704663034063029129198463466447717634018186728441937976046446078952328761142143728490384902786831 [5445578413285628,6008141819767600,6743490483629177,7745670742529390,9192108778253713,11462327619160883,15540257042750851,25013321733817665,71511799459072297]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n432 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab484 FermatRank64Midwindow.lab433) : False:=by
  exact _c.finish FermatRank60Midwindow.lab484 FermatRank64Midwindow.lab433 h 1219767446077951 39 1014432350921414532465101014611052683024534990351753777112620832906365891393457306557979746767177903132114944 507216175460711417758114130579162726829728756240289309552271026852980388580111427029123064658808921305846871 [4764858252662031,5159471781537437,5652940070149283,6287728308152438,7134688915326616,8321541598684427,10104248257854577,13081917393651047,19061718294822837,37199253643776514]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n430 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab484 FermatRank62Midwindow.lab1148) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828648012613111∈X
  · exact n431 _c _card _cover (admitChoice h (req 828648012613111 hp) (FermatRank60Midwindow.kill828648012613111 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n432 _c _card _cover (exclude h req hp (by decide +kernel))

end FermatRank66Midwindow
#print axioms FermatRank66Midwindow.n430
