import BinaryChildSieveSets13
import BinaryChildSieveSets25
import BinaryRank56Clash12
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank60Clash00
import FermatRank60Clash01
import FermatRank60Clash03
import FermatRank62Sets01
import FermatRank62Sets02
import FermatRank62Sets03
import FermatRank62Sets04
import FermatRank62Sets05
import FermatRank62Sets09
import FermatRank62Sets10
import FermatRank62Sets11
import FermatRank62Sets12
import FermatRank62Sets21
import FermatRank64NineGate
import FermatRank64Sets02
import FermatRank64Sets03
import FermatRank64Sets04
import FermatRank64Sets08
import FermatRank64Sets09
import FermatRank66Sets02
import FermatRank66Sets04
import FermatRank68Extra0713
import FermatRank68Sets00
import FermatRank68Sets03
import FermatRank68Sets04
import FermatRank68Tree180

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank68Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5849 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab309 lab315) : False:=by
  exact _c.finish FermatRank62Midwindow.lab309 lab315 h 980794302729343 40 722646669189678541549568490931552893360463930966762924503220599277615218668225308106597359963534037630304735199232 361323334594843304290158640080911862944910847700694033516690229472091528261484713635110698199891216620251826086329 [3583210188200399,3844791654948657,4164835064326334,4565404918905039,5081266949157382,5770563607112211,6738432748148078,8196513895846695,10643534362670776,15601893459369957,31012350344882333]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5847 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab309 FermatRank62Midwindow.lab1709) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n5848 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5849 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5851 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab46 lab379) : False:=by
  exact _c.finish lab46 lab379 h 1219767446077951 40 172292392060680041682617304547203276958576185933771830678753995723155789057785346056603755942233571441246208 86146196030341169216433364064862573500841833791826391132705490810424711370017658865771628559410471806804327 [3000629121149288,3117329216871002,3250396608305408,3403534259946133,3581653265928863,3791409312240947,4042052854749072,4346830159234324,4725402026823346,5208261423083585,5845385150845218]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5852 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s532 lab307) : False:=by
  exact _c.finish FermatWindowSuccessorSieve.s532 lab307 h 980794302729343 41 1346034312974062825645447691775025601238876452607592427177765591587154602013948016067216843298699776884736 673017156487041316872388779777373201519047238407479293806685891361263608765012759977303560859057408696761 [2786103094137996,2920494002702166,3076502869264318,3259802077841031,3478238742449355,3742987399108810,4070522801490429,4486185122147062,5031070246807844,5776529077239508,6858290249833355,8570215963137896]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5850 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s532 FermatRank62Midwindow.lab1696) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n5851 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5852 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5846 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s532 FermatRank62Midwindow.lab1709) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n5847 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5850 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5840 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s532 FermatRank62Midwindow.lab1713) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:245191092879871∈X
  · exact n5841 _c _card _cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5846 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5834 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s532 FermatWindowSuccessorSieve.s1039) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:180458904744991∈X
  · exact n5835 _c _card _cover (admitChoice h (req 180458904744991 hp) (FermatRank60Midwindow.kill180458904744991 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5840 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5857 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab390 FermatRank62Midwindow.lab947) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5859 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab774 FermatRank62Midwindow.lab774) : False:=by
  exact _c.completeState row5859 (by simpa only [same5859] using h) (close5859)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5860 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab114 FermatRank62Midwindow.lab114) : False:=by
  exact _c.completeState row5860 (by simpa only [same5860] using h) (close5860)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5858 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab114 FermatRank62Midwindow.lab774) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n5859 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5860 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5856 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab114 FermatRank62Midwindow.lab947) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n5857 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5858 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5864 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab984 FermatRank62Midwindow.lab984) : False:=by
  exact _c.completeState row5864 (by simpa only [same5864] using h) (close5864)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5865 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab438 FermatRank62Midwindow.lab438) : False:=by
  exact _c.completeState row5865 (by simpa only [same5865] using h) (close5865)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5863 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab438 FermatRank62Midwindow.lab984) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n5864 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5865 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5867 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab859 FermatRank62Midwindow.lab859) : False:=by
  exact _c.finish FermatRank62Midwindow.lab859 FermatRank62Midwindow.lab859 h 3000000000000001 38 451307971632247212719921081475341515035289527087966007119618720074916460749087419877054902646061078332550197430799888650097936826368 225653985816124424709623168511641401242559146637820047423041404138736545885455063875812065648973081698894382632038417176701001331679 [10478224471283244,11235152318169064,12162565057303655,13325370527502908,14826215296709327,16837577023529365,19673317018921399,23970889488453887,31253192138409429]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5868 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab238 FermatRank62Midwindow.lab238) : False:=by
  exact _c.finish FermatRank62Midwindow.lab238 FermatRank62Midwindow.lab238 h 3000000000000001 39 369995094625115413273379067356955081400557532654982617345648946830138991958131357750577848301329427266716024422006784 184997547312558529209232493815261666785920834003132374539255602014998383923736824216386618063982606430528458683076129 [8771146577815482,9238855242884842,9789058093416514,10445691485262366,11242943778201796,12231402217489420,13489225068049027,15143888095543900,17418368997878614,20741193184426973]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5866 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab238 FermatRank62Midwindow.lab859) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n5867 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5868 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5862 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab238 FermatRank62Midwindow.lab984) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n5863 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5866 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5873 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab745 FermatRank64Midwindow.lab745) : False:=by
  exact _c.finish FermatRank64Midwindow.lab745 FermatRank64Midwindow.lab745 h 3000000000000001 36 121147061161537344851201015789846452344228800295882507233654097669446554303087383138560696728831012166049831890226796554538264116645286903808 60573530580768798071112263973078749608385676139731864132998619346618764802010023054576285605119261889329488590496405905671767231869775530013 [17355551109068462,20104186067090775,24154630055891930,30718697557095908,43188909115304519,76055398221045044,403962626515982385]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5874 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab222 FermatRank66Midwindow.lab222) : False:=by
  exact _c.finish FermatRank66Midwindow.lab222 FermatRank66Midwindow.lab222 h 3000000000000001 37 60573530580768672425600507894923226172114400147941253616827048834723277151543691569280348364415506083024915945113398277269132058322643451904 30286765290384420014546704094178919541572152804379872141480452923678921151850603713639181921302574532014564504345760599864525943466282033887 [13372159450291045,14792842005924484,16664475605197603,19242275668543701,23018821585234656,29083608839542508,40420225525786703,69186685064708614]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5872 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab222 FermatRank64Midwindow.lab745) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n5873 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5874 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5876 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab345 FermatRank66Midwindow.lab345) : False:=by
  exact _c.finish FermatRank66Midwindow.lab345 FermatRank66Midwindow.lab345 h 3000000000000001 37 99319801943456005014667962606818952047275779932475149559252784658268114849661323925675498972266190214559749638228527498133504 49659900971728146227690916130978638205974682417403957888444551442190746556897217086181844728486302716837101756375482894024163 [12784663043852228,14058329905771531,15713204147056136,17950546972695304,21143554018364831,26070817389247499,34672019987649693,53498883352856426]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5877 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab194 FermatRank64Midwindow.lab194) : False:=by
  exact _c.finish FermatRank64Midwindow.lab194 FermatRank64Midwindow.lab194 h 3000000000000001 38 49659900971728002507333981303409476023637889966237574779626392329134057424830661962837749486133095107279874819114263749066752 24829950485864090313017840935385043734654608301638352438665953471209848481901790986661940650038703850113571157338099359784737 [10594486816426531,11372585468780949,12328325856970456,13530381135033271,15088057574731812,17186564449216306,20166738824952818,24731980158302142,32604991611132586]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5875 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab194 FermatRank66Midwindow.lab345) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n5876 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5877 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5871 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab194 FermatRank64Midwindow.lab745) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n5872 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5875 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5880 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab666 FermatRank64Midwindow.lab666) : False:=by
  exact _c.finish FermatRank64Midwindow.lab666 FermatRank64Midwindow.lab666 h 3000000000000001 37 60573530580768672425600507894923226172114400147941253616827048834723277151543691569280348364415506083024915945113398277269132058322643451904 30286765290384431092693813687955590886598162956460182149785794102609177302997184882776716547800489382780631436268013662884167284567429105431 [11810830237057961,12859969174566309,14192729933071331,15942098601866257,18339603173485999,21827339982487229,27367801261165842,37528867855032294]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5881 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab311 FermatRank64Midwindow.lab311) : False:=by
  exact _c.finish FermatRank64Midwindow.lab311 FermatRank64Midwindow.lab311 h 3000000000000001 38 49659900971728002507333981303409476023637889966237574779626392329134057424830661962837749486133095107279874819114263749066752 24829950485864099395197518065259588142749230906384377183486683671322711152379703881470506346449896927785786734998815340661481 [9614055470627496,10223216947942356,10955970184198399,11854174558953821,12980998335546113,14436455264496912,16388855383563977,19145102837232411,23330331793076555]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5879 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab311 FermatRank64Midwindow.lab666) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n5880 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5881 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5883 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab396 FermatRank64Midwindow.lab396) : False:=by
  exact _c.finish FermatRank64Midwindow.lab396 FermatRank64Midwindow.lab396 h 3000000000000001 38 473230707662255253325003967929087704469643751155791043881461319021275602746435090385002721596996141273632155821198424041165094205645651968 236615353831128609160373814917640695440084236510998064776896401753265614480795219424541094990534857083704725957350592921264145301008363841 [9151555136528508,9688485332113590,10328109487834357,11103005076855064,12061158280583710,13276295835595694,14867817631548595,17042645709376237,20193411528990009]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5884 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab336 FermatRank62Midwindow.lab336) : False:=by
  exact _c.finish FermatRank62Midwindow.lab336 FermatRank62Midwindow.lab336 h 3000000000000001 39 387967976341625019588546728932886531434671015361231052965831190071359823631489546584669917860414805525624022024330185539584 193983988170813474307520364649816351546790175683680464277760226339365616318813717764093572043982881511746966528428243635391 [7843723828772138,8191782899201892,8593736164604090,9063151715690685,9618569285862763,10286007033154995,11103155182115657,12126748118110194,13446331812344613,15211993245319652]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatRank68Midwindow
#print axioms FermatRank68Midwindow.n5884
