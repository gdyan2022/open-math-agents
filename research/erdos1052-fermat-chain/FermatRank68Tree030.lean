import BinaryChildSieveClash01
import BinaryRank56Clash11
import BinaryRank56Clash12
import BinaryRank56Sets09
import BinaryRank56Sets18
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank58Sets00
import FermatRank58Sets01
import FermatRank58Sets02
import FermatRank60Clash00
import FermatRank60Sets01
import FermatRank60Sets02
import FermatRank60Sets15
import FermatRank60Sets16
import FermatRank62Sets01
import FermatRank62Sets04
import FermatRank62Sets22
import FermatRank64NineGate
import FermatRank64Sets01
import FermatRank64Sets05
import FermatRank64Sets10
import FermatRank68Tree029

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank68Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1007 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab225 FermatRank60Midwindow.lab1212) : False:=by
  exact _c.finish FermatRank60Midwindow.lab225 FermatRank60Midwindow.lab1212 h 1219767446077951 42 20538540259304863293184730637273991809800211370791956103846157004244237636967636847387229249106608128 10269270129652623095802778259639680598959088155812609900805708611431458375066394930207884234264489597 [2252865626946747,2300386176097392,2352489220870715,2409871188102087,2473377154724516,2544042744567772,2623151041904172,2712311200077981,2813569048154170,2929565997307088,3063772785204483,3220842680585570,3407162008274808]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1010 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab109 FermatRank64Midwindow.lab431) : False:=by
  exact _c.finish FermatRank64Midwindow.lab109 FermatRank64Midwindow.lab431 h 1219767446077951 41 1411419275761090901464000958850689244844656115169458836920352732964092223961377554895697968678777417246688935936 705709637880558145939866644175846528953300638836815826926325133690968030418266432704082041185484281718893311211 [2279135202678956,2329719218298800,2385376159923061,2446909437200441,2515301565036558,2591767019650356,2677824986844135,2775401321094071,2886974380855616,3015788470265014,3166174513392645,3344046557034225]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1011 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab352 FermatRank64Midwindow.lab804) : False:=by
  exact _c.finish FermatRank62Midwindow.lab352 FermatRank64Midwindow.lab804 h 1219767446077951 42 5384055097735214083128618028177553308988266609584886540886646981720601431105244193721477824277802681106432 2692027548867663800101501884292581907638593855514526514445748877547389550591694613088493612930282843756699 [1992037896752644,2023281771743012,2057160315330825,2094021453393478,2134277193934296,2178419092782749,2227038425479817,2280852825375099,2340741942668814,2407795901675069,2483382256166693,2569240240938502,2667616248770110]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1009 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab352 FermatRank60Midwindow.lab1280) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:323137607512171∈X
  · exact n1010 _c _card _cover (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1011 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1012 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab185 FermatRank62Midwindow.lab1795) : False:=by
  exact lower_fail h _c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1008 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab185 FermatRank60Midwindow.lab1280) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n1009 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1012 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1006 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab185 FermatRank60Midwindow.lab1286) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:166840907614207∈X
  · exact n1007 _c _card _cover (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1008 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1014 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab219 FermatRank60Midwindow.lab1208) : False:=by
  exact _c.finish FermatRank60Midwindow.lab219 FermatRank60Midwindow.lab1208 h 1219767446077951 43 1663320912823549705665600033209986579901137242538815963690554079446325632784525581927311212544 831660456411795811965865506660432848124524264444694216259292506191958118190015488178184232557 [1706244218878957,1722601860631460,1740097819997655,1758855202566038,1779015529100238,1800742312686060,1824225503415116,1849687056407420,1877387968967236,1907637259913469,1940803546590973,1977330140724738,2017754977517162,2062737285127215]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1015 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab102 FermatRank60Midwindow.lab1277) : False:=by
  exact lower_fail h _c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1013 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab102 FermatRank60Midwindow.lab1283) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:166840907614207∈X
  · exact n1014 _c _card _cover (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1015 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1005 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab102 FermatRank60Midwindow.lab1286) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:152470918411831∈X
  · exact n1006 _c _card _cover (admitChoice h (req 152470918411831 hp) (FermatRank60Midwindow.kill152470918411831 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1013 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1018 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab222 FermatRank60Midwindow.lab1223) : False:=by
  exact lower_fail h _c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1020 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab135 FermatRank62Midwindow.lab1783) : False:=by
  exact lower_fail h _c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1021 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab164 FermatRank62Midwindow.lab1809) : False:=by
  exact lower_fail h _c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1019 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab164 FermatRank60Midwindow.lab1305) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:200613794127871∈X
  · exact n1020 _c _card _cover (admitChoice h (req 200613794127871 hp) (FermatRank56Midwindow.kill200613794127871 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1021 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1017 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab164 FermatRank60Midwindow.lab1311) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:166840907614207∈X
  · exact n1018 _c _card _cover (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1019 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1023 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab200 FermatRank60Midwindow.lab1218) : False:=by
  exact lower_fail h _c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1024 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set368 FermatRank60Midwindow.lab1300) : False:=by
  exact lower_fail h _c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1022 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set368 FermatRank60Midwindow.lab1308) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:166840907614207∈X
  · exact n1023 _c _card _cover (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1024 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1016 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set368 FermatRank60Midwindow.lab1311) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:152470918411831∈X
  · exact n1017 _c _card _cover (admitChoice h (req 152470918411831 hp) (FermatRank60Midwindow.kill152470918411831 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1022 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1004 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set368 FermatRank58Midwindow.lab91) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:103581759832063∈X
  · exact n1005 _c _card _cover (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1016 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1000 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set368 FermatRank56Midwindow.set727) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:76235434510093∈X
  · exact n1001 _c _card _cover (admitChoice h (req 76235434510093 hp) (FermatWindowSuccessorSieve.kill76235434510093 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1004 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n920 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set368 FermatRank56Midwindow.set729) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:70369817919487∈X
  · exact n921 _c _card _cover (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1000 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1028 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab213 FermatRank60Midwindow.lab1205) : False:=by
  exact _c.finish FermatRank60Midwindow.lab213 FermatRank60Midwindow.lab1205 h 1219767446077951 43 53227081378768055205178920593985786370596109113411319244330001320641524900292701690805759246336 26613540689384606149711685473822102318635812824837921525277803265131017095295033255805797600871 [1978027727874743,2007744415957869,2039885342091399,2074759768806884,2112731898811314,2154233642085804,2199781116725127,2249996222715099,2305635206446837,2367627009658597,2437125549674914,2515582215882466,2604848331038494,2707323095981416]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1029 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab8 FermatRank60Midwindow.lab1274) : False:=by
  exact lower_fail h _c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1027 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab8 FermatRank58Midwindow.lab71) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:166840907614207∈X
  · exact n1028 _c _card _cover (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1029 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1033 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab226 FermatRank60Midwindow.lab1213) : False:=by
  exact _c.finish FermatRank60Midwindow.lab226 FermatRank60Midwindow.lab1213 h 1219767446077951 42 11026713091883522667687507491021009725348875899761397163440255726281970499698262147622640380302948572239757312 5513356545941864120718879470930889944992905653722984176781859483874950213887237266460206814367675006144712091 [2252826293690909,2300344165785836,2352444187633072,2409822719498335,2473324754386936,2543985809013032,2623088829069868,2712242785881926,2813493265339279,2929481347440951,3063677308858859,3220733760283633,3407036059353594]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1036 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab110 FermatRank64Midwindow.lab432) : False:=by
  exact _c.finish FermatRank64Midwindow.lab110 FermatRank64Midwindow.lab432 h 1219767446077951 41 757761516138943401240545123042898911554635594300299868530681094637713097373751712278113138878882083586836502892033081344 378880758069478516535421165311489018429249550666545730569891834694976902606428793329446469666804038449271044748735001533 [2279093964957987,2329675052597372,2385328671615932,2446858152327376,2515245908653376,2591706286552685,2677758301298069,2775327580383633,2886892174433733,3015695961124776,3166069259114284,3343925231053414]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1037 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab356 FermatRank64Midwindow.lab805) : False:=by
  exact _c.finish FermatRank62Midwindow.lab356 FermatRank64Midwindow.lab805 h 1219767446077951 42 2890586676758714166198273963726211573441855723867051698012882397110460874672901232426389439854136150521218940796928 1445293338379387556042167222049165838331233533302179403706053364225310574627888213102794265179654480333666395501197 [1992007143901250,2023249272885232,2057125879132023,2093984857171885,2134238176716000,2178377346384212,2226993582922959,2280804445642740,2340689490359038,2407738719419790,2483319526585063,2569170933122495,2667539041343745]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1035 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab356 FermatRank60Midwindow.lab1281) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:323137607512171∈X
  · exact n1036 _c _card _cover (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1037 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1038 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab186 FermatRank62Midwindow.lab1796) : False:=by
  exact lower_fail h _c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1034 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab186 FermatRank60Midwindow.lab1281) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n1035 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1038 _c _card _cover (exclude h req hp (by decide +kernel))

end FermatRank68Midwindow
#print axioms FermatRank68Midwindow.n1034
