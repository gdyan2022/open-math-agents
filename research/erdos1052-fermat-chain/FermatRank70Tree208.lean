import BinaryRank56Clash11
import BinaryRank56Clash12
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank60Clash00
import FermatRank60Clash01
import FermatRank60Sets01
import FermatRank60Sets14
import FermatRank62Sets01
import FermatRank62Sets02
import FermatRank62Sets03
import FermatRank62Sets04
import FermatRank62Sets05
import FermatRank62Sets10
import FermatRank62Sets11
import FermatRank62Sets12
import FermatRank62Sets14
import FermatRank62Sets15
import FermatRank62Sets16
import FermatRank62Sets21
import FermatRank64NineGate
import FermatRank64Sets00
import FermatRank64Sets09
import FermatRank64Sets11
import FermatRank68Sets00
import FermatRank68Sets03
import FermatRank68Sets04
import FermatRank70Sets00
import FermatRank70Sets01
import FermatRank70Sets02
import FermatRank70Sets03
import FermatRank70Sets04
import FermatRank70Sets06
import FermatRank70Tree206
import FermatRank70Tree207

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank70Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6716 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab34 lab364) : False:=by
  exact _c.finish lab34 lab364 h 1219767446077951 41 1551871905366500078354186915731546125738684061444924211863324760285439294525958186338679671441659222102496088097320742158336 775935952683260313242432685779726909663662052400278136976109859336391391197134145287193297252363800568974324670494085858603 [3096473791980421,3220342425406658,3361718028517166,3524594350066507,3714279868871049,3937987317647916,4205771667092959,4532083129094321,4938463365861199,5458504005544355,6147642121035285,7104366190102701]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6717 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab69 lab281) : False:=by
  exact _c.finish FermatRank64Midwindow.lab69 lab281 h 980794302729343 42 12123999260675781862142085279152704107333469230038470405182224689729994488484048330770934933137962672675750688260318298112 6061999630337979595239895430926463699962456739767212771723987184718353723701712518763757566307710458150187375932832122229 [2871554403187524,3013234063267126,3177866499693511,3371521029323844,3602613660312497,3883162635971683,4230946672007568,4673426143111837,5255372061661639,6055058414718086,7222812824337894,9088709803709715,12545774443314941]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6715 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab69 FermatRank62Midwindow.lab1710) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n6716 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6717 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6718 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab107 FermatRank64Midwindow.lab774) : False:=by
  exact _c.finish FermatRank60Midwindow.lab107 FermatRank64Midwindow.lab774 h 721835618979967 43 22582708412177454423424015341611027917514497842711341390725643727425475583382040878331167498860438675947022974976 11291354206088932476621085409033971817326552912767617807820327117951788736767713469518857984588064966070513599861 [2365373765264203,2500954499041649,2660915411223567,2852482249366591,3086049180716369,3377129258664943,3749948030663976,4244559019280742,4932294059720048,5953702065131363,7629395309785548,10884284893356797,19940030229139563,177195344983157538]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6714 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab107 FermatRank62Midwindow.lab1710) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n6715 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6718 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6710 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab107 FermatRank62Midwindow.lab1714) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:245191092879871∈X
  · exact n6711 _c _card _cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6714 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6706 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab107 FermatRank62Midwindow.lab1717) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:180458904744991∈X
  · exact n6707 _c _card _cover (admitChoice h (req 180458904744991 hp) (FermatRank60Midwindow.kill180458904744991 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6710 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6668 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab107 FermatRank60Midwindow.lab1138) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:152470918411831∈X
  · exact n6669 _c _card _cover (admitChoice h (req 152470918411831 hp) (FermatRank60Midwindow.kill152470918411831 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6706 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6622 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab107 FermatRank60Midwindow.lab1141) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:103582970397343∈X
  · exact n6623 _c _card _cover (admitChoice h (req 103582970397343 hp) (FermatRank60Midwindow.kill103582970397343 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6668 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6723 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab827 FermatRank62Midwindow.lab827) : False:=by
  exact _c.finish FermatRank62Midwindow.lab827 FermatRank62Midwindow.lab827 h 3000000000000001 40 107600205333768656902294416779361132391760236522666456012634925860146632373115401238692975675120610793244885785770389711880192 53800102666884704550870832284104497554471715098147933159145019880038735485555227610191674579641320106654446660018601646151169 [5721897601890890,5858182848443159,6008835034718210,6176252372757988,6363398288619389,6573978360693455,6812688165412438,7085567554926565,7400518799693781,7768084406899920,8202650283711214]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6724 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab200 FermatRank62Midwindow.lab200) : False:=by
  exact _c.finish FermatRank62Midwindow.lab200 FermatRank62Midwindow.lab200 h 3000000000000001 41 88213704735068181341500059928168077802791007198091177307522045810255763997586097180981123042423588577918058496 44106852367534435168037068213673936703953991290679203438952317549200245978918771075227545837910694397269125119 [5249332912360865,5349608329730044,5459241485877264,5579606393937231,5712359908757975,5859518454504505,6023561162171807,6207570667886092,6415428655536752,6652092697390438,6923996762028716,7239645024638942]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6722 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab200 FermatRank62Midwindow.lab827) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n6723 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6724 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6726 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab388 FermatRank62Midwindow.lab944) : False:=by
  exact _c.finish FermatRank62Midwindow.lab388 FermatRank62Midwindow.lab944 h 1219767446077951 41 369995094625115413273379067356955081400557532654982617345648946830138991958131357750577848301329427266716024422006784 184997547312559387322701963031594434188216211367049167741754647055602190884381180808737028408670179454491084050746879 [4512978262281910,4839637816420541,5238237111277330,5735481564605528,6373161253676156,7220553049872227,8401466685751130,10161050055883531,13062672331469547,18752336107493662,34964023418372817,449120318485223119]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6728 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab61 FermatRank62Midwindow.lab1198) : False:=by
  exact _c.finish lab61 FermatRank62Midwindow.lab1198 h 1219767446077951 41 352854818940272725366000239712672311211164028792364709230088183241023055990344388723924492169694354311672233984 176427409470138379398550001543806515653950960192879237432672163677375563170091160887571120881039249366376982143 [3586784357714718,3769664712368963,3983170646739404,4235698112638918,4539020701650868,4910178075766049,5374790888170409,5973240399386884,6773086999170013,7896562857754551,9589899908681944,12434000208933412]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6729 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab111 lab151) : False:=by
  exact _c.finish FermatRank62Midwindow.lab111 lab151 h 1219767446077951 42 689169568242720166730469218188813107834304743735087322715015982892623156231141384226415023768934285764984832 344584784121364438100294097213886924348950439849479255191978765958789888518678098469644726674813945232051711 [3323407907804727,3469342341381963,3637033727839035,3831739499080268,4060559380758724,4333319837345797,4664022158985721,5073323056044161,5593022485994914,6274748999843380,7208268794660448,8564677000572549,10715474768351286]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6727 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab111 FermatRank62Midwindow.lab1198) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828652498124287∈X
  · exact n6728 _c _card _cover (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6729 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6725 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab111 FermatRank62Midwindow.lab1246) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n6726 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6727 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6721 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab111 FermatRank62Midwindow.lab1265) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:207163124531071∈X
  · exact n6722 _c _card _cover (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6725 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6732 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab266 FermatRank62Midwindow.lab880) : False:=by
  exact _c.finish FermatRank62Midwindow.lab266 FermatRank62Midwindow.lab880 h 1219767446077951 41 1411419275761090901464000958850689244844656115169458836920352732964092223961377554895697968678777417246688935936 705709637880551995125045185432049237338553287542663796368913603622495522759985735831477272936582213709808755039 [4421203762587036,4731676049574428,5108834078759123,5576747768151147,6172655279713520,6957394957111169,8037621425380469,9618938185009813,12155299314376578,16886215002727184,28831618292297776,117471975744567046]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6734 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab55 FermatRank68Midwindow.lab389) : False:=by
  exact _c.finish FermatRank68Midwindow.lab55 FermatRank68Midwindow.lab389 h 1219767446077951 41 352854818940272725366000239712672311211164028792364709230088183241023055990344388723924492169694354311672233984 176427409470138473916968136897059147063554858156585745995242921747862168207673360284332143695299281367114027103 [3426206615588752,3588487108929627,3776533663218668,3997011952866054,4259103842989467,4575818389736841,4966217869347989,5459402019058322,6102116262571499,6974516771543832,8226514517032993,10174752473365876]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6735 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab164 FermatRank68Midwindow.lab312) : False:=by
  exact _c.finish FermatRank62Midwindow.lab164 FermatRank68Midwindow.lab312 h 980794302729343 42 2756678272970880666921876872755252431337218974940349290860063931570492624924565536905660095075737143059939328 1378339136485458736968031965451929274579175696519859818294693793736061689882860304261506227681131114269217729 [3145609336208763,3324586072908622,3535823918009581,3788909640135510,4097646052041054,4482655950182558,4976187958857975,5631652915603640,6544389418056834,7902851286510257,10139011215739179,14509409763903017,26858550200036125]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6733 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab164 FermatRank62Midwindow.lab1703) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n6734 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6735 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6731 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab164 FermatRank62Midwindow.lab1706) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:245191092879871∈X
  · exact n6732 _c _card _cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6733 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6738 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab436 FermatRank62Midwindow.lab982) : False:=by
  exact _c.finish FermatRank62Midwindow.lab436 FermatRank62Midwindow.lab982 h 1219767446077951 41 5919921514001846612374065077711281302408920522479721877530383149282223871330101724009245572821270836267456390752108544 2959960757000954527515572172239248205446509031723599043269825853857124931775676227733726546123145931936739216582133599 [3887034816054761,4111817773967311,4377974488795846,4698085710003448,5090408160420705,5582482466901840,6217893972578149,7069948839818669,8272213523219434,10096451645058611,13193724333855412,19610746132700071]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6740 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab63 FermatRank62Midwindow.lab1216) : False:=by
  exact _c.finish lab63 FermatRank62Midwindow.lab1216 h 1219767446077951 41 5645677103044363605856003835402756979378624460677835347681410931856368895845510219582791874715109668986755743744 2822838551522218200122608400768920315840713407737536815304528948919859093988603138533335879866226789175253692383 [3179815968338284,3312903885763875,3465381814903795,3641820187108227,3848348314110685,4093380971347722,4388793145005449,4751902399258234,5208990453752377,5801965534652858,6602004089216129,7740506255920477]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6741 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab236 lab174) : False:=by
  exact _c.finish FermatRank62Midwindow.lab236 lab174 h 1219767446077951 42 11026713091883522667687507491021009725348875899761397163440255726281970499698262147622640380302948572239757312 5513356545941839075514487539939768433599375313007481820144831628378550966741191152869423455545949415274596191 [2978595298298590,3087168533310224,3210028227196705,3350192760554987,3511595212140850,3699458251736012,3920869878151053,4185697844549522,4508100483075359,4909143083627211,5421594751605886,6099367789897131,7037849805178538]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6739 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab236 FermatRank62Midwindow.lab1216) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828652498124287∈X
  · exact n6740 _c _card _cover (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6741 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6737 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab236 FermatRank62Midwindow.lab1281) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n6738 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6739 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6744 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab38 lab368) : False:=by
  exact _c.finish lab38 lab368 h 1219767446077951 41 1479980378500461653093516269427820325602230130619930469382595787320555967832525431002311393205317709066864097688027136 739990189250240624742488787162638051357737358411664322518128484970924493054355241933540942214416834660605897341040223 [3096447406571617,3220313173327605,3361685334348158,3524557465328116,3714237800163122,3937938715290699,4205714646199612,4532014969522502,4938379982582532,5458398953260710,6147504570491512,7104176373416750]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6745 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab75 lab496) : False:=by
  exact _c.finish FermatRank64Midwindow.lab75 lab496 h 980794302729343 42 11562346707034856664793095854904846293767422895468206792051529588441843498691604929705557759416544602084875763187712 5781173353517512889789446084698371012182511948381407862253894144951273980937229803383374102143194325063695971773889 [2871532251948452,3013209077375825,3177838014184720,3371488144200868,3602575124572034,3883116654712369,4230890569353014,4673355736613088,5255280410702863,6054933062994067,7222628887697284,9088409164942669,12545182514104285]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6743 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab75 FermatRank64Midwindow.lab900) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n6744 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6745 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6746 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab141 FermatRank64Midwindow.lab903) : False:=by
  exact _c.finish FermatRank60Midwindow.lab141 FermatRank64Midwindow.lab903 h 721835618979967 43 21536549007585005210327163068400409619822023241721478834844249465394473632223168257075469492779196430155776 10768274503792698362250390411461217079013188221681726016470823303869556723700599435588346926418720777956801 [2365359084624915,2500937696462865,2660895926615768,2852459298505573,3086021628675815,3377095395777804,3749905150111183,4244502555046475,4932215637426414,5953584439148309,7629196301327229,10883867207543718,19938583207648773,177077337213000538]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatRank70Midwindow
#print axioms FermatRank70Midwindow.n6746
