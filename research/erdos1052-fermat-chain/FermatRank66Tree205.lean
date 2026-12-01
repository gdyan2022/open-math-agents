import BinaryChildSieveClash00
import BinaryChildSieveClash01
import BinaryChildSieveSets05
import BinaryChildSieveSets07
import BinaryChildSieveSets08
import BinaryChildSieveSets10
import BinaryChildSieveSets12
import BinaryChildSieveSets14
import BinaryChildSieveSets15
import BinaryChildSieveSets16
import BinaryChildSieveSets17
import BinaryRank56Clash08
import BinaryRank56Clash09
import BinaryRank56Clash10
import BinaryRank56Clash11
import BinaryRank56Clash12
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank60Clash01
import FermatRank60Sets09
import FermatRank62Clash00
import FermatRank62Sets00
import FermatRank62Sets03
import FermatRank62Sets05
import FermatRank62Sets06
import FermatRank62Sets08
import FermatRank62Sets09
import FermatRank62Sets11
import FermatRank62Sets12
import FermatRank62Sets13
import FermatRank64NineGate
import FermatRank64Sets01
import FermatRank64Sets05
import FermatRank66Extra700
import FermatRank66Tree204

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank66Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6599 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab279 FermatRank62Midwindow.lab887) : False:=by
  exact _c.finish FermatRank62Midwindow.lab279 FermatRank62Midwindow.lab887 h 1219767446077951 38 17656274625818029325153342423639379756995487409412438607011103205898105363206257553952473088 8828137312909078637141021529202227463656612488128942113461102183317437351198734896384538989 [5243790579855362,5757108103814963,6420534984518771,7311192129690398,8569946644935919,10484430963561099,13747500987241442,20558837314008096]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6601 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab453 FermatRank62Midwindow.lab995) : False:=by
  exact _c.finish FermatRank62Midwindow.lab453 FermatRank62Midwindow.lab995 h 1219767446077951 38 2260037637016086304458153520347761779559010270216138650366575528915906506227438479127701618688 1130018818508051989790768991126400989384278952249294730925414418304039750876806406836587567689 [4858887168058459,5285040513145522,5824239967171010,6528345820283587,7486666261197514,8867204456348630,11027826585740120,14890087311427099]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6602 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s224 FermatRank62Midwindow.lab698) : False:=by
  exact _c.finish FermatWindowSuccessorSieve.s224 FermatRank62Midwindow.lab698 h 1219767446077951 39 8621227844637709631422530480292665896970452836627167288579640237254934259378055446265856 4310613922318901867690042712400672957154349216489724508950640187192631468587889688573401 [3572940975883621,3764034938099185,3988908325404035,4257386238748793,4583513176319949,4988090491095452,5503295374599688,6181688964328564,7115395016415961,8481951296614426]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6600 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s224 FermatRank62Midwindow.lab995) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:323137607512171∈X
  · exact n6601 _c _card _cover (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6602 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6598 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s224 FermatRank60Midwindow.lab725) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:272575268329471∈X
  · exact n6599 _c _card _cover (admitChoice h (req 272575268329471 hp) (FermatRank62Midwindow.kill272575268329471 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6600 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6596 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s224 FermatRank60Midwindow.lab726) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:83420448834847∈X
  · exact n6597 _c _card _cover (admitChoice h (req 83420448834847 hp) (FermatWindowSuccessorSieve.kill83420448834847 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6598 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6594 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s224 FermatWindowSuccessorSieve.s576) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:70369817919487∈X
  · exact n6595 _c _card _cover (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6596 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6592 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s224 FermatWindowSuccessorSieve.s577) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:70368206127103∈X
  · exact n6593 _c _card _cover (admitChoice h (req 70368206127103 hp) (FermatRank56Midwindow.kill70368206127103 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6594 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6590 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s224 FermatWindowSuccessorSieve.s580) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:7674622441183∈X
  · exact n6591 _c _card _cover (admitChoice h (req 7674622441183 hp) (FermatRank56Midwindow.kill7674622441183 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6592 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6588 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s224 FermatWindowSuccessorSieve.s584) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:6269183097343∈X
  · exact n6589 _c _card _cover (admitChoice h (req 6269183097343 hp) (FermatRank56Midwindow.kill6269183097343 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6590 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6586 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s224 FermatWindowSuccessorSieve.s588) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:5213778052177∈X
  · exact n6587 _c _card _cover (admitChoice h (req 5213778052177 hp) (FermatWindowSuccessorSieve.kill5213778052177 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6588 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6584 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s224 FermatWindowSuccessorSieve.s706) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:4764716586241∈X
  · exact n6585 _c _card _cover (admitChoice h (req 4764716586241 hp) (FermatRank56Midwindow.kill4764716586241 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6586 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6605 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s291 FermatWindowSuccessorSieve.s634) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6607 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s307 FermatWindowSuccessorSieve.s655) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6609 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s333 FermatWindowSuccessorSieve.s676) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6612 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s507 FermatWindowSuccessorSieve.s695) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6616 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1055 FermatRank62Midwindow.lab1055) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6617 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab501 FermatRank62Midwindow.lab501) : False:=by
  exact _c.completeState row6617 (by simpa only [same6617] using h) (close6617)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6615 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab501 FermatRank62Midwindow.lab1055) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n6616 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6617 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6619 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab723 FermatRank62Midwindow.lab723) : False:=by
  exact _c.completeState row6619 (by simpa only [same6619] using h) (close6619)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6620 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab33 FermatRank62Midwindow.lab33) : False:=by
  exact _c.finish FermatRank62Midwindow.lab33 FermatRank62Midwindow.lab33 h 3000000000000001 37 1346034312974062825645447691775025601238876452607592427177765591587154602013948016067216843298699776884736 673017156487032898582651964532607071672461802945059330834667508671922594709954245046297908915741568774911 [16760200836451487,19207401823887780,22713348104851237,28154766943815957,37745455083296790,59155833953610793,149317874389097541]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6618 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab33 FermatRank62Midwindow.lab723) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n6619 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6620 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6614 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab33 FermatRank62Midwindow.lab1055) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:609883723038847∈X
  · exact n6615 _c _card _cover (admitChoice h (req 609883723038847 hp) (FermatRank60Midwindow.kill609883723038847 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6618 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6622 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab280 FermatRank62Midwindow.lab1064) : False:=by
  exact _c.finish FermatRank62Midwindow.lab280 FermatRank62Midwindow.lab1064 h 609883723038847 37 86146196030340020841308652273601638479288092966885915339376997861577894528892673028301877971116785720623104 43073098015170463823927378965023252253846994970138119491368913046315809526137957003718878966475589022415773 [3514982624255597,4050992537312092,4829548533129240,6063419018425186,8317076005317672,13745209847212784,45030194468736352]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6624 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab105 FermatRank62Midwindow.lab1077) : False:=by
  exact _c.finish FermatRank64Midwindow.lab105 FermatRank62Midwindow.lab1077 h 609883723038847 37 11026881346172644425540713171982481603549030759317973112493652946980918894023513891124648782408360909711867904 5513440673086383414290861409001844876651502357352890971225306353263804067502957206279872132327809892902271673 [3333206482804950,3805188866696916,4475068799170668,5500325815823129,7265849436544301,11026352243565003,24554813969996665]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6625 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s429 FermatRank64Midwindow.lab455) : False:=by
  exact _c.finish FermatWindowSuccessorSieve.s429 FermatRank64Midwindow.lab455 h 609883723038847 38 42063572280439463301420240367969550038714889143987263349305174737098581312935875502100526353084368027648 21031786140220030198581056974142010691009510887825507899039892906953973455654692813080331066630565424457 [2676983998648487,2946933899741191,3297982133097324,3773133832268628,4452329430115529,5502939308945985,7344269835694715,11407621051077690,27833838147705299]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6623 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s429 FermatRank62Midwindow.lab1077) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:323137607512171∈X
  · exact n6624 _c _card _cover (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6625 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6621 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s429 FermatRank62Midwindow.lab1081) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:272575268329471∈X
  · exact n6622 _c _card _cover (admitChoice h (req 272575268329471 hp) (FermatRank62Midwindow.kill272575268329471 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6623 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6613 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s429 FermatWindowSuccessorSieve.s692) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:83420448834847∈X
  · exact n6614 _c _card _cover (admitChoice h (req 83420448834847 hp) (FermatWindowSuccessorSieve.kill83420448834847 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6621 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6611 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s429 FermatWindowSuccessorSieve.s695) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:70369817919487∈X
  · exact n6612 _c _card _cover (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6613 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6630 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s636 FermatWindowSuccessorSieve.s636) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6631 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab503 FermatRank62Midwindow.lab503) : False:=by
  exact _c.completeState row6631 (by simpa only [same6631] using h) (close6631)

end FermatRank66Midwindow
#print axioms FermatRank66Midwindow.n6631
