import BinaryChildSieveClash01
import BinaryChildSieveSets12
import BinaryChildSieveSets30
import BinaryChildSieveSets31
import BinaryRank56Clash10
import BinaryRank56Clash11
import BinaryRank56Clash12
import BinaryRank56Sets08
import FermatMiddleSixteen
import FermatRank60Clash00
import FermatRank60Sets00
import FermatRank60Sets01
import FermatRank60Sets13
import FermatRank60Sets17
import FermatRank60Sets18
import FermatRank62Sets00
import FermatRank62Sets01
import FermatRank62Sets03
import FermatRank62Sets05
import FermatRank62Sets09
import FermatRank62Sets10
import FermatRank62Sets11
import FermatRank62Sets12
import FermatRank62Sets15
import FermatRank62Sets20
import FermatRank62Sets24
import FermatRank64NineGate
import FermatRank70NonminimalTree042
import FermatRank70NonminimalTree047
import FermatRank70NonminimalTree050
import FermatVariableOrdinaryContext

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank70Nonminimal
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1682 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab132 FermatRank62Midwindow.lab783) : False:=by
  exact _c.finish FermatRank62Midwindow.lab132 FermatRank62Midwindow.lab783 h 1219767446077951 41 18274388630409034892036754874159393915423926356985860100742414749898625290054295093410610398658888498586749351673447785168896 9137194315204567920976763220031299052110696548217322650113651458510400229090576863572766095850742061101659906427297773783047 [7421996548468798,8502874174546397,10039997167870762]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1680 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab132 FermatRank62Midwindow.lab957) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n1681 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1682 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1685 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab449 FermatRank62Midwindow.lab992) : False:=by
  exact _c.finish FermatRank62Midwindow.lab449 FermatRank62Midwindow.lab992 h 1219767446077951 40 156975803044002071928441506028966384715854307358333380534239873341765229872283422981063673523274896722281261368773322217728084312850432 78487901522001305521175834411870757691738276566649719059633398657043046617935371364547857961311106872499255316815255340815979342558823 [11646948823605835,14916539295335695]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1686 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab249 FermatRank62Midwindow.lab867) : False:=by
  exact _c.finish FermatRank62Midwindow.lab249 FermatRank62Midwindow.lab867 h 1219767446077951 41 292390218086544558272588077986550302646782821711773761611878635998378004640868721494569766378542215977387989626775164562702336 146195109043273300615603193075190787662919716137620191040026990149466975198744905899910361991532343649174738098681058856892007 [5867959749217063,6485854112207805,7293210122692372]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1684 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab249 FermatRank62Midwindow.lab992) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n1685 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1686 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1687 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab77 FermatRank62Midwindow.lab1668) : False:=by
  exact _c.finish FermatRank62Midwindow.lab77 FermatRank62Midwindow.lab1668 h 281474439839743 42 571074644700282340376148589817481059856997698655808128148200460934332040314196721669081574958090265580835917239795243286528 285537322350144329814993290577017352412215489220230353865292032706309560532375767230835310793641050135964845190580374721977 [3795564427751510,5457332845173443,10100737191405272,95732176294942991]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1683 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab77 FermatRank62Midwindow.lab1675) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:245191092879871∈X
  · exact n1684 _c _card _cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1687 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1679 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab77 FermatRank60Midwindow.lab1109) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:180458904744991∈X
  · exact n1680 _c _card _cover (admitChoice h (req 180458904744991 hp) (FermatRank60Midwindow.kill180458904744991 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1683 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1689 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab108 FermatRank62Midwindow.lab942) : False:=by
  exact _c.finish FermatRank62Midwindow.lab108 FermatRank62Midwindow.lab942 h 281474439839743 42 1479957796136629001894146546732710268377676027897336821054637800293573949187060540552168690435993429381967522255863808 739978898068323441925498172034355169441340409186741085182570621388161203478044498036596815823413150808653209303522007 [3476030501574755,4806549639033729,8036474471830144,27376365677925148]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1690 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab125 FermatRank62Midwindow.lab1673) : False:=by
  exact _c.finish FermatRank60Midwindow.lab125 FermatRank62Midwindow.lab1673 h 245191092879871 43 46248681129269656309192079585397195886802375871791775657957431259174185912095641892255271576124794668186485070495744 23124340564635235702036567152017327174872944006002275175461388781571843022545288987538082274223751259565382183663337 [2439830423159197,3100609439336739,4330708756986781,7422774008049840,29762600684420043]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1688 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab125 FermatRank62Midwindow.lab1677) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:180458904744991∈X
  · exact n1689 _c _card _cover (admitChoice h (req 180458904744991 hp) (FermatRank60Midwindow.kill180458904744991 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1690 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1678 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab125 FermatRank60Midwindow.lab1109) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:152470918411831∈X
  · exact n1679 _c _card _cover (admitChoice h (req 152470918411831 hp) (FermatRank60Midwindow.kill152470918411831 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1688 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1693 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab121 FermatRank62Midwindow.lab1270) : False:=by
  exact _c.finish FermatRank62Midwindow.lab121 FermatRank62Midwindow.lab1270 h 207163124531071 42 544619221401483860374592389886361179215429018646057251117897473272640266718098375004846167524423852520786206474108928 272309610700746063392283325197336328690037635289698846400428459666902879416974673487202211139213254415057970627886713 [2767102934658030,3960887471549605,7240996379383912,55955073680589632]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1694 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab65 FermatRank62Midwindow.lab1936) : False:=by
  exact _c.finish FermatRank62Midwindow.lab65 FermatRank62Midwindow.lab1936 h 207163124531071 43 17019350668796370636706012183948786850482156832689289097434296039770008334940574218901442735138245391274568952315904 8509675334398361636760721205724391366039164106741555073768529687766368696747114633160920275509579450415040197002183 [2075313883110593,2642732171248211,3705200011894731,6411884473162350,27634063501141937]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1692 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab65 FermatRank60Midwindow.lab1440) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:180458904744991∈X
  · exact n1693 _c _card _cover (admitChoice h (req 180458904744991 hp) (FermatRank60Midwindow.kill180458904744991 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1694 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1696 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab88 FermatRank62Midwindow.lab1261) : False:=by
  exact _c.finish FermatRank62Midwindow.lab88 FermatRank62Midwindow.lab1261 h 207163124531071 43 44106179360646873768989638886830516707231880065719390542943412074255166923614160434966346336483759563623890944 22053089680323916251562109913470129011468368061413725370598772473678838439714158761791614746641791602600944553 [1978197754830999,2483760445968396,3393273041896632,5512971293061544,16059285303222255]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1697 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s493 FermatRank62Midwindow.lab1935) : False:=by
  exact _c.finish FermatWindowSuccessorSieve.s493 FermatRank62Midwindow.lab1935 h 207163124531071 44 1378318105020214805280926215213453647100996252053730954466981627320473966362942513592698323015117486363246592 689159052510126201786480553204050377728051390064550474017729419850422785243543263295857027460749408126249623 [1612998711872647,1915259036741435,2383092670647748,3203865054434085,5018865007852084,12409255197488709]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1695 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s493 FermatRank62Midwindow.lab1938) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:180458904744991∈X
  · exact n1696 _c _card _cover (admitChoice h (req 180458904744991 hp) (FermatRank60Midwindow.kill180458904744991 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1697 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1691 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s493 FermatRank60Midwindow.lab1440) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:152470918411831∈X
  · exact n1692 _c _card _cover (admitChoice h (req 152470918411831 hp) (FermatRank60Midwindow.kill152470918411831 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1695 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1677 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s493 FermatWindowSuccessorSieve.s1228) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:103581759832063∈X
  · exact n1678 _c _card _cover (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1691 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1665 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s493 FermatWindowSuccessorSieve.s1230) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:76235434510093∈X
  · exact n1666 _c _card _cover (admitChoice h (req 76235434510093 hp) (FermatWindowSuccessorSieve.kill76235434510093 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1677 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1699 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab52 FermatRank60Midwindow.lab1104) : False:=by
  exact _c.finish FermatRank60Midwindow.lab52 FermatRank60Midwindow.lab1104 h 180458904744991 44 39173558942476889568458906108904114869844918463600630376440325701977962137738294488966593773568 19586779471239000495697800722711027341455753886301523098686012936269723040427966689062973296451 [1550837702336815,1883458976785402,2429303301413764,3490110330752097,6445321668302137,58679800978062406]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1702 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab67 FermatRank60Midwindow.lab1108) : False:=by
  exact _c.finish FermatRank62Midwindow.lab67 FermatRank60Midwindow.lab1108 h 180458904744991 43 8115334977186727839191035304460069717527006134268280273659486263375082174449439924632956733952884149065875456 4057667488593466481952803365762341602188581738796590825359558977806134620278271629369565720477959669993843271 [1701206043104698,2128224736129776,2888680791912775,4623260744694666,12538280356724854]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1703 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab76 FermatRank62Midwindow.lab1676) : False:=by
  exact _c.finish FermatRank60Midwindow.lab76 FermatRank62Midwindow.lab1676 h 180458904744991 44 657223259866666351298181854912803858460200083566215913561700655412435898024657118113002160523405426688 328611629933343636939061905672287206800304697208613034380996267727863038186609005881705323790626998551 [1382134684840888,1635392279920540,2023905420452291,2695501074729225,4136888752358228,9448419855109463]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1701 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab76 FermatRank60Midwindow.lab1108) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:152470918411831∈X
  · exact n1702 _c _card _cover (admitChoice h (req 152470918411831 hp) (FermatRank60Midwindow.kill152470918411831 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1703 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1704 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set350 FermatRank60Midwindow.lab1439) : False:=by
  exact _c.finish FermatRank56Midwindow.set350 FermatRank60Midwindow.lab1439 h 152470918411831 45 19586779471238444784229453054452057434922459231800315188220162850988981068869147244483296886784 9793389735619628710286329283320494125990695806978488498080078369626366448997649890241364743529 [1084624240073967,1259647930209967,1515591163930799,1925444969751907,2687729397591541,4599877315499063,18247694269390228]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1700 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set350 FermatRank60Midwindow.lab1441) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:103581759832063∈X
  · exact n1701 _c _card _cover (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1704 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1698 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set350 FermatWindowSuccessorSieve.s1229) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:76235434510093∈X
  · exact n1699 _c _card _cover (admitChoice h (req 76235434510093 hp) (FermatWindowSuccessorSieve.kill76235434510093 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1700 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1664 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set350 FermatWindowSuccessorSieve.s1230) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:70369817919487∈X
  · exact n1665 _c _card _cover (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1698 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1554 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set350 FermatWindowSuccessorSieve.s1238) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:70369549481983∈X
  · exact n1555 _c _card _cover (admitChoice h (req 70369549481983 hp) (FermatRank56Midwindow.kill70369549481983 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1664 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1392 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set350 FermatWindowSuccessorSieve.s1239) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:70368206127103∈X
  · exact n1393 _c _card _cover (admitChoice h (req 70368206127103 hp) (FermatRank56Midwindow.kill70368206127103 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1554 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1260 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set350 FermatWindowSuccessorSieve.s1240) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:51791682765247∈X
  · exact n1261 _c _card _cover (admitChoice h (req 51791682765247 hp) (FermatRank56Midwindow.kill51791682765247 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1392 _c _card _cover (exclude h req hp (by decide +kernel))

end FermatRank70Nonminimal
#print axioms FermatRank70Nonminimal.n1260
