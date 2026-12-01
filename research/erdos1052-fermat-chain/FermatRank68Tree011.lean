import BinaryChildSieveSets30
import BinaryRank56Clash11
import BinaryRank56Clash12
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank58Sets00
import FermatRank60Clash01
import FermatRank60Sets02
import FermatRank60Sets04
import FermatRank60Sets09
import FermatRank60Sets17
import FermatRank62Sets06
import FermatRank62Sets07
import FermatRank62Sets09
import FermatRank62Sets13
import FermatRank62Sets14
import FermatRank64NineGate
import FermatRank64Sets02
import FermatRank64Sets04
import FermatRank64Sets06
import FermatRank68Extra0034
import FermatRank68Tree008
import FermatRank68Tree009
import FermatRank68Tree010

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank68Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n327 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab3 FermatRank60Midwindow.lab1365) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:180458891050561∈X
  · exact n328 _c _card _cover (admitChoice h (req 180458891050561 hp) (FermatRank56Midwindow.kill180458891050561 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n335 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n325 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab3 FermatWindowSuccessorSieve.s1213) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:103581759832063∈X
  · exact n326 _c _card _cover (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n327 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n403 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab765 FermatRank60Midwindow.lab765) : False:=by
  exact _c.completeState row403 (by simpa only [same403] using h) (close403)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n404 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab582 FermatRank62Midwindow.lab582) : False:=by
  exact _c.completeState row404 (by simpa only [same404] using h) (close404)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n402 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab582 FermatRank60Midwindow.lab765) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n403 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n404 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n406 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1060 FermatRank62Midwindow.lab1060) : False:=by
  exact _c.completeState row406 (by simpa only [same406] using h) (close406)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n407 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab507 FermatRank62Midwindow.lab507) : False:=by
  exact _c.finish FermatRank62Midwindow.lab507 FermatRank62Midwindow.lab507 h 3000000000000001 40 507216175460707266232550507305526341512267495175876888556310416453182945696728653278989873383588951566057472 253608087730354590373264393083538255085760468623513053748887660934311670278078304312661283824686535132375487 [10597283304595017,11333193398566607,12226962174695517,13335484823798336,14746731280770923,16604316457184526,19159762227671293,22897284116355525,28883847963204421,40023120799674802,67993451602725174]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n405 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab507 FermatRank62Midwindow.lab1060) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n406 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n407 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n401 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab507 FermatRank60Midwindow.lab765) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828648012613111∈X
  · exact n402 _c _card _cover (admitChoice h (req 828648012613111 hp) (FermatRank60Midwindow.kill828648012613111 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n405 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n410 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1132 FermatRank62Midwindow.lab1132) : False:=by
  exact _c.finish FermatRank62Midwindow.lab1132 FermatRank62Midwindow.lab1132 h 3000000000000001 39 59683418391719110742303820886621564578923251724940225689493208880292283143876905503517614700821153339952362892100597685027864576 29841709195859656462797325468351003688224873950021234465399348744563402573299835945215632329604308484619653965764903787039932471 [11512589926304132,12441629296631454,13598296648139161,15077929722580885,17037745889048704,19756770654045855,23782143652494573,30352976028612859,43000072202684299,77400241734936043]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n411 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab569 FermatRank62Midwindow.lab569) : False:=by
  exact _c.finish FermatRank62Midwindow.lab569 FermatRank62Midwindow.lab569 h 3000000000000001 40 48930161715354474853125821873156221708401765241344940177555688023806680729406125770058425042435145453983905087488 24465080857677340361533569825923277170920930260070883241703241295545604527529553798806806393022493501992639320521 [9507004549017983,10066878245947831,10732166995719114,11535736752367390,12525700473484690,13775419733251171,15402568131122136,17608538868565526,20769005837756449,25674491802485396,34321378688218896]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n409 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab569 FermatRank62Midwindow.lab1132) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n410 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n411 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n413 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab753 FermatRank62Midwindow.lab753) : False:=by
  exact _c.finish FermatRank62Midwindow.lab753 FermatRank62Midwindow.lab753 h 3000000000000001 40 4833482648055728834340884587339265503262677262758288663661776086539350389270421226156909338260683534183946475493233000448 2416741324027875520600134585347523202595560091324053061030616886847762824936566559329734040687979177192409940308259010111 [8706287664272408,9152679296446365,9674838771961299,10293845617360788,11039398073437082,11954719491003293,13105247051884929,14595006061762366,16599972543738823,19443286054505917,23789748767219451]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n414 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab231 FermatRank60Midwindow.lab231) : False:=by
  exact _c.finish FermatRank60Midwindow.lab231 FermatRank60Midwindow.lab231 h 3000000000000001 41 3962626370786775517441800838324424543064589806061538191846175128540491763255692603742108385809288684109824 1981313185393398485964785930160069360101329122235644871131628916663333560759534358760848236220441233460161 [7572666517897455,7872658535325126,8214776490738678,8608563642510532,9066681291612969,9606295487106828,10251276045959272,11035823101903132,12010733503501505,13254858475931119,14897573628574018,17166965084994980]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n412 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab231 FermatRank62Midwindow.lab753) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n413 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n414 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n408 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab231 FermatRank62Midwindow.lab1132) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828648012613111∈X
  · exact n409 _c _card _cover (admitChoice h (req 828648012613111 hp) (FermatRank60Midwindow.kill828648012613111 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n412 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n400 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab231 FermatRank60Midwindow.lab765) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:609883723038847∈X
  · exact n401 _c _card _cover (admitChoice h (req 609883723038847 hp) (FermatRank60Midwindow.kill609883723038847 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n408 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n419 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab769 FermatRank60Midwindow.lab769) : False:=by
  exact _c.finish FermatRank60Midwindow.lab769 FermatRank60Midwindow.lab769 h 3000000000000001 38 122231640866240738800238225175800964257634819532677582212082091786838595878659902471204074907281722040222439203022024058937066651648 61115820433120557499487750868179912764929637746513342242588475319756940297665502000056005140587291402637227752690380856938638373887 [12346671832400542,13481905591294557,14931032160630800,16845124785009749,19490728378670800,23386245831184848,29691418240937792,41643205496999392,72977461521882277]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n420 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab235 FermatRank64Midwindow.lab235) : False:=by
  exact _c.finish FermatRank64Midwindow.lab235 FermatRank64Midwindow.lab235 h 3000000000000001 39 100208971193045964499201683196223942058806815214274437483634049072756082133823745577079654486907177889759037619175424 50104485596523177535886764972804499283656529248652396098728783741835435798477350037532397981222728457374271363124737 [10006206677672863,10661436760338383,11451866982638292,12424157004624391,13649228137581584,15240388686919009,17390562926340536,20457119921337408,25184532952719003,33423171209075773]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n418 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab235 FermatRank60Midwindow.lab769) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n419 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n420 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n422 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab480 FermatRank64Midwindow.lab480) : False:=by
  exact _c.finish FermatRank64Midwindow.lab480 FermatRank64Midwindow.lab480 h 3000000000000001 39 9898972463218132652730131634870815750681963034128975183179317425232589597225822671169350324757879878008722381810141184917504 4949486231609087532624439626661977091711078869419643428396962772518177165144021209469026548359802209355972863076195245632967 [9102499390871164,9617321297538169,10227009665747917,10960447241242145,11859565791605119,12987653762029507,14444936874301144,16400128965327975,19160985739677277,23354709347705977]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n423 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab509 FermatRank62Midwindow.lab509) : False:=by
  exact _c.finish FermatRank62Midwindow.lab509 FermatRank62Midwindow.lab509 h 3000000000000001 40 8115458807371316259720808116888421464196279922814030216900966663250927131147658452463837974137423225056919552 4057729403685678841996031820027392676708740087885179081756068753056564070471601177337614210262468214823797817 [7836428800218722,8174331111413275,8562995809886952,9014790795683288,9546456917917323,10181228069624839,10952317162094089,11908918110279419,13127132121684701,14731278385457202,16939270596759092]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n421 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab509 FermatRank64Midwindow.lab480) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n422 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n423 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n417 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab509 FermatRank60Midwindow.lab769) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828648012613111∈X
  · exact n418 _c _card _cover (admitChoice h (req 828648012613111 hp) (FermatRank60Midwindow.kill828648012613111 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n421 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n426 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1137 FermatRank62Midwindow.lab1137) : False:=by
  exact _c.finish FermatRank62Midwindow.lab1137 FermatRank62Midwindow.lab1137 h 3000000000000001 39 954934694267505771876861134185945033262772027599043611031891342084676530302030488056281835213138453439237806273609562960445833216 477467347133755138347335499497254718164293210746343413714292973213850192139857417800545835349295298868024169202516658702663295361 [8267249564428125,8667733011161634,9134127573091091,9684163639806487,10342557413175622,11144827361845005,12143919567649403,13422391071427163,15116475105527124,17468171366676154]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n427 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab228 FermatRank64Midwindow.lab228) : False:=by
  exact _c.finish FermatRank64Midwindow.lab228 FermatRank64Midwindow.lab228 h 3000000000000001 40 782882587445671597650013149970499547334428243861519042840891008380906891670498012320934800678962327263742481399808 391441293722837966328498454765271654181272124253149702731643242048136993630639238268409957292002097166278459382911 [7223818465609173,7494372916133317,7801959910104650,8154741361408765,8563467861236644,9042593361714049,9612020116087916,10299932877506371,11147607756317707,12218011701546766,13612205843171396]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n425 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab228 FermatRank62Midwindow.lab1137) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n426 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n427 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n429 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab368 FermatRank64Midwindow.lab368) : False:=by
  exact _c.finish FermatRank64Midwindow.lab368 FermatRank64Midwindow.lab368 h 3000000000000001 40 77335722368891661349454153397428248052202836204132618618588417384629606228326739618510549412170936546943143607891728007168 38667861184446059750650367185387148298107018898492081714188204498342551393649747458997931676537993831512845875617940380601 [6751972992886224,6975669784675935,7227731847099198,7513919568320178,7841666338057155,8220733466623744,8664198889195374,9189996548184630,9823400898754681,10601210689584791,11579162388761353]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n430 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab360 FermatRank60Midwindow.lab360) : False:=by
  exact _c.finish FermatRank60Midwindow.lab360 FermatRank60Midwindow.lab360 h 3000000000000001 41 63402021932588408279068813413190792689033436896984611069538802056647868212091081659873734172948618945757184 31701010966294417931872524341151955249992696423216316133183693311523866752157239095394354975934411408110151 [6079457575803847,6239578554550801,6417264296374907,6615572721472806,6838315300400350,7090304410620541,7377704974402001,7708545544761886,8093480086190693,8546956687055828,9089071595276790,9748628207632440]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n428 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab360 FermatRank64Midwindow.lab368) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n429 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n430 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n424 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab360 FermatRank62Midwindow.lab1137) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828648012613111∈X
  · exact n425 _c _card _cover (admitChoice h (req 828648012613111 hp) (FermatRank60Midwindow.kill828648012613111 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n428 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n416 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab360 FermatRank60Midwindow.lab769) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:609883723038847∈X
  · exact n417 _c _card _cover (admitChoice h (req 609883723038847 hp) (FermatRank60Midwindow.kill609883723038847 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n424 _c _card _cover (exclude h req hp (by decide +kernel))

end FermatRank68Midwindow
#print axioms FermatRank68Midwindow.n416
