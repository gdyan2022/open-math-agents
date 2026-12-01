import BinaryRank56Clash12
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank60Clash01
import FermatRank60Clash03
import FermatRank62Sets05
import FermatRank62Sets23
import FermatRank64NineGate
import FermatRank64Sets02
import FermatRank64Sets03
import FermatRank64Sets07
import FermatRank64Sets09
import FermatRank64Sets10
import FermatRank66Sets02
import FermatRank66Sets03
import FermatRank66Sets04
import FermatRank66Sets05
import FermatRank68Extra0219
import FermatRank68Tree070

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank68Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2329 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab358 FermatRank66Midwindow.lab358) : False:=by
  exact _c.completeState row2329 (by simpa only [same2329] using h) (close2329)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2330 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab281 FermatRank64Midwindow.lab281) : False:=by
  exact _c.completeState row2330 (by simpa only [same2330] using h) (close2330)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2328 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab281 FermatRank66Midwindow.lab358) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n2329 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2330 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2324 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab281 FermatRank64Midwindow.lab764) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n2325 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2328 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2333 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab749 FermatRank64Midwindow.lab749) : False:=by
  exact _c.completeState row2333 (by simpa only [same2333] using h) (close2333)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2334 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab225 FermatRank66Midwindow.lab225) : False:=by
  exact _c.finish FermatRank66Midwindow.lab225 FermatRank66Midwindow.lab225 h 3000000000000001 37 81091145066005543924931032251905730415682593284451684273293669310803243804024292955444485028308576060744183119111688188281749504 40545572533002874429960101634635723396808665471560472425203434754246817354450311974984442188907803067108565383030683860955670297 [14640605684656488,16409250236342804,18811629768966703,22262704716322825,27640864404478184,37185469816655507,58799223290034721,154731284057685646]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2332 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab225 FermatRank64Midwindow.lab749) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n2333 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2334 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2336 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab348 FermatRank66Midwindow.lab348) : False:=by
  exact _c.finish FermatRank66Midwindow.lab348 FermatRank66Midwindow.lab348 h 3000000000000001 37 132961648266227348917305922428273782251962468503851504003637022939137346346179623725186363129084053898295303471104 66480824133113850923210052901056941417859007452679280218402167673251112145436369647700230725140535359001410099253 [13939289189087200,15510325649213727,17608281190294793,20551657592648354,24980423683718072,32398465284236221,47373971161220638,93447918063953935]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2337 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab199 FermatRank64Midwindow.lab199) : False:=by
  exact _c.finish FermatRank64Midwindow.lab199 FermatRank64Midwindow.lab199 h 3000000000000001 38 66480824133113674458652961214136891125981234251925752001818511469568673173089811862593181564542026949147651735552 33240412066556948486523160532981429076524337815141464078862900303895612748515133814798447238532425390222887036647 [11353293955114285,12277214511555915,13430933504233883,14912360565679205,16884233922104500,19638419946295264,23755680186414533,30580649981025884,44093033609861389]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2335 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab199 FermatRank66Midwindow.lab348) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n2336 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2337 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2331 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab199 FermatRank64Midwindow.lab749) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n2332 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2335 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2323 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab199 FermatRank64Midwindow.lab764) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828652498124287∈X
  · exact n2324 _c _card _cover (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2331 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2340 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab611 FermatRank64Midwindow.lab611) : False:=by
  exact _c.finish FermatRank64Midwindow.lab611 FermatRank64Midwindow.lab611 h 3000000000000001 37 324364580264022175699724129007622921662730373137806737093174677243212975216097171821777940113234304242976732476446752753126998016 162182290132011526682107964405615582043949696830085122128842466439301348810246906953698454083053704050996604560891504166720830023 [13674347751220643,15174103877124039,17164185573699796,19932039566689117,24044364045158878,30795001855843352,43922019079914378,80544913280539943]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2341 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab264 FermatRank64Midwindow.lab264) : False:=by
  exact _c.finish FermatRank64Midwindow.lab264 FermatRank64Midwindow.lab264 h 3000000000000001 38 265923296532454697834611844856547564503924937007703008007274045878274692692359247450372726258168107796590606942208 132961648266227817690182264291096832863167269354693345632520484116855783469444946784119823965432161281886844319673 [10778231610892052,11590420581626664,12591999987722734,13857957388696426,15508887151841482,17751879672629231,20975013842853212,26000355178999639,34926035389616078]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2339 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab264 FermatRank64Midwindow.lab611) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n2340 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2341 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2343 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab190 FermatRank64Midwindow.lab843) : False:=by
  exact _c.finish FermatRank66Midwindow.lab190 FermatRank64Midwindow.lab843 h 2887385612654527 38 633524570828168311913523689468013518872520260034778783385106791490650342218939788714410039283660750474563930618060063970951168 316762285414085395312900615327694587678923488012252486691779433021644633693397166573571764930469763360534556016860112081110471 [9712274356970205,10375070741171463,11180448255689341,12179960185549651,13453419370243887,15131336706885465,17442775580658789,20830024792965852,26271950334530654]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2344 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab472 FermatRank66Midwindow.lab419) : False:=by
  exact _c.finish FermatRank62Midwindow.lab472 FermatRank66Midwindow.lab419 h 2887385612654527 39 519381438539950581708226259485444461921728392593169937514207120856005259164764155176509230972984585540216029184 259690719269976519815308036702244889154015671818321187642082290925279110157101810911680554612943287591150398521 [8241056018286920,8663794095989157,9159016430401686,9747113794622074,10456916612898813,11330565335325271,12432193600559979,13864429051973252,15802372989580709,18571290566674820]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2342 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab472 FermatRank64Midwindow.lab843) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n2343 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2344 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2338 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab472 FermatRank64Midwindow.lab852) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828652498124287∈X
  · exact n2339 _c _card _cover (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2342 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2322 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab472 FermatRank62Midwindow.lab1911) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n2323 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2338 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2349 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab759 FermatRank64Midwindow.lab759) : False:=by
  exact _c.finish FermatRank64Midwindow.lab759 FermatRank64Midwindow.lab759 h 3000000000000001 36 10379666568448709622391172128243933493207371940409815586981589671782815206915109498296894083623497735775255439246296088100063936512 5189833284224367288060297072593851109980586767414562860210509095266835291466013527763050535523742679829925285921848870627831006899 [14974434888857260,16901973790231534,19569125447812307,23502643031002525,29885201569410674,42037846472043112,74239527189689317]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2350 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab258 FermatRank66Midwindow.lab258) : False:=by
  exact _c.finish FermatRank66Midwindow.lab258 FermatRank66Midwindow.lab258 h 3000000000000001 37 5189833284224354811195586064121966746603685970204907793490794835891407603457554749148447041811748867887627719623148044050031968256 2594916642112185441473066204371843185478748139239604300267815261972615020111934616856377036119888088966569376540242749583029942801 [11947910152200306,13027229394355846,14402644860042364,16215371557534494,18713396716202833,22375913431101952,28264662368953133,39295687738651298]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2348 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab258 FermatRank64Midwindow.lab759) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n2349 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2350 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2352 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab353 FermatRank66Midwindow.lab353) : False:=by
  exact _c.finish FermatRank66Midwindow.lab353 FermatRank66Midwindow.lab353 h 3000000000000001 37 8509545489038550330707579035409522064125597984246496256232769468104790166155495918411927240261379449490899422150656 4254772744519288882425440615439990672260017057809905078034988961763888447722646189866115300782907700275349738902349 [11476690911256946,12454194195959927,13686528462147286,15288279808311961,17454845754149477,20548924186793311,25328332681470839,33685440770988825]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2353 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab276 FermatRank64Midwindow.lab276) : False:=by
  exact _c.finish FermatRank64Midwindow.lab276 FermatRank64Midwindow.lab276 h 3000000000000001 38 4254772744519275165353789517704761032062798992123248128116384734052395083077747959205963620130689724745449711075328 2127386372259645914807480888997823969390046144092355792621860180044474147424727887507888181958219515636051994682351 [9702282184635438,10325761148494492,11077135687932027,12000256652423794,13161608134471561,14667073299626903,16696195565070467,19579718761482800,24001197745466987]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2351 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab276 FermatRank66Midwindow.lab353) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n2352 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2353 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2347 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab276 FermatRank64Midwindow.lab759) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n2348 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2351 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2356 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab733 FermatRank64Midwindow.lab733) : False:=by
  exact _c.finish FermatRank64Midwindow.lab733 FermatRank64Midwindow.lab733 h 3000000000000001 37 20272786266501385981232758062976432603920648321112921068323417327700810951006073238861121257077144015186045779777922047070437376 10136393133250729591873839635041427880857426882896606284960723823562303257105332771962890650091040697486882501974862395753654323 [10246821337599270,10983839112102426,11887742168064134,13022449775959121,14489301229060102,16459134029407331,19244189085152798,23482583896519811]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2357 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab213 FermatRank66Midwindow.lab213) : False:=by
  exact _c.finish FermatRank66Midwindow.lab213 FermatRank66Midwindow.lab213 h 3000000000000001 38 10136393133250692990616379031488216301960324160556460534161708663850405475503036619430560628538572007593022889888961023535218688 5068196566625368306567618387983773991045695358325704452304730863144769133230139113821120449509514307357738927713846529048402577 [8829910540462633,9319380396347752,9898573461971753,10594649335747811,11446959570009626,12514753696283735,13891575802699811,15734275286378732,18327463840178566]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2355 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab213 FermatRank64Midwindow.lab733) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n2356 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2357 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2359 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab336 FermatRank66Midwindow.lab336) : False:=by
  exact _c.finish FermatRank66Midwindow.lab336 FermatRank66Midwindow.lab336 h 3000000000000001 38 16620206033278418614663240303534222781495308562981438000454627867392168293272452965648295391135506737286912933888 8310103016639246126940654358306490607040743759599543590505185363947509017879019945995675610349689384958806208973 [8576514605000788,9030180681165803,9564197721254296,10201986853197384,10977051358815642,11939056037468838,13164908711422677,14780408775032523,17006440060866984]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2360 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab182 FermatRank64Midwindow.lab182) : False:=by
  exact _c.finish FermatRank64Midwindow.lab182 FermatRank64Midwindow.lab182 h 3000000000000001 39 8310103016639209307331620151767111390747654281490719000227313933696084146636226482824147695567753368643456466944 4155051508319625941585093939464977599812465309426468304819497726057352465189698489302950508952884460104170242927 [7612158175895489,7933112287263918,8302076952339562,8730695658144553,9234708051828816,9835924917310576,10565467791437111,11469330844492799,12618470659158829,14128399504676676]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatRank68Midwindow
#print axioms FermatRank68Midwindow.n2360
