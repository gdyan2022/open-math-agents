import BinaryChildSieveSets10
import BinaryChildSieveSets32
import BinaryRank56Clash11
import BinaryRank56Clash12
import FermatMiddleSixteen
import FermatRank60Clash00
import FermatRank60Clash01
import FermatRank60Clash02
import FermatRank60Sets01
import FermatRank60Sets02
import FermatRank60Sets06
import FermatRank60Sets07
import FermatRank60Sets11
import FermatRank60Sets14
import FermatRank60Sets17
import FermatRank60Sets18
import FermatRank60Sets19
import FermatRank62Sets08
import FermatRank62Sets17
import FermatRank62Sets18
import FermatRank62Sets22
import FermatRank62Sets23
import FermatRank64NineGate
import FermatRank70NonminimalTree054
import FermatRank70NonminimalTree055
import FermatVariableOrdinaryContext

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank70Nonminimal
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1853 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1445 FermatRank62Midwindow.lab1445) : False:=by
  exact _c.finish FermatRank62Midwindow.lab1445 FermatRank62Midwindow.lab1445 h 3000000000000001 42 119856731931719439942033622318317487653153839338985447044212477973648983555480912967496965738443690647201251328 59928365965859822414117363882314986641305034374005424197483315144218282016015078641157513424088964480693404353 [24569652392263575,29794507418388413,38359766052156274,54974029483667596]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1854 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab529 FermatRank60Midwindow.lab529) : False:=by
  exact _c.finish FermatRank60Midwindow.lab529 FermatRank60Midwindow.lab529 h 3000000000000001 43 3657737180533430174012256540475997548008845194671186738409804625660674546981229033431914237623403645239296 1828868590266719583522111775392389806649638157945546354253806670266439684159602440063841178785184861351259 [17489396161373345,19761922547940715,22879898918479446,27422943450506494,34657446491549876]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1852 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab529 FermatRank62Midwindow.lab1445) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1334745081479167∈X
  · exact n1853 _c _card _cover (admitChoice h (req 1334745081479167 hp) (FermatRank60Midwindow.kill1334745081479167 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1854 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1848 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab529 FermatRank62Midwindow.lab1470) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n1849 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1852 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1840 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab529 FermatRank60Midwindow.lab955) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980794302729343∈X
  · exact n1841 _c _card _cover (admitChoice h (req 980794302729343 hp) (FermatRank60Midwindow.kill980794302729343 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1848 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1858 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab951 FermatRank60Midwindow.lab951) : False:=by
  exact _c.finish FermatRank60Midwindow.lab951 FermatRank60Midwindow.lab951 h 3000000000000001 41 36549334950900784903546533330926031464695369313286813764109974226809881763741709519557225759793322007198479988422325057880064 18274667475450412129828973959794623688971694343756723524853103983676545640260638520582756309384584581600431825115822549516521 [38075985637937188,53802429276042003,95092375089508927]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1859 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1391 FermatRank62Midwindow.lab1391) : False:=by
  exact _c.finish FermatRank62Midwindow.lab1391 FermatRank62Midwindow.lab1391 h 3000000000000001 42 1115397184780907742417801920499451643820049112343957939578551459558407036247000412584143852532755188207961425427927400448 557698592390454889567042972553794165423870706085715137910248307250578306888754662314270818536816606180529767497392386963 [23001083719047928,27467602568999988,34502560355618345,47215443858880710]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1857 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1391 FermatRank60Midwindow.lab951) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1334745081479167∈X
  · exact n1858 _c _card _cover (admitChoice h (req 1334745081479167 hp) (FermatRank60Midwindow.kill1334745081479167 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1859 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1861 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1452 FermatRank62Midwindow.lab1452) : False:=by
  exact _c.finish FermatRank62Midwindow.lab1452 FermatRank62Midwindow.lab1452 h 3000000000000001 42 29964182982929859985508405579579371913288459834746361761053119493412245888870228241874241434610922661800312832 14982091491464958408127403809170592043036896660554059739405649355992187929986525873598676637424945786786082071 [22144627071762493,26226752194216110,32521490542738929,43496561808239874]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1862 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab560 FermatRank60Midwindow.lab560) : False:=by
  exact _c.finish FermatRank60Midwindow.lab560 FermatRank60Midwindow.lab560 h 3000000000000001 43 914434295133357543503064135118999387002211298667796684602451156415168636745307258357978559405850911309824 457217147566679981470068435748547482377092134074660678365894372878089152273157759618898615873343975253613 [16251993132544208,18162193652858652,20715831441436147,24303856676989157,29714376488607948]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1860 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab560 FermatRank62Midwindow.lab1452) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1334745081479167∈X
  · exact n1861 _c _card _cover (admitChoice h (req 1334745081479167 hp) (FermatRank60Midwindow.kill1334745081479167 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1862 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1856 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab560 FermatRank60Midwindow.lab951) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n1857 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1860 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1865 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1457 FermatRank60Midwindow.lab1375) : False:=by
  exact _c.finish FermatRank62Midwindow.lab1457 FermatRank60Midwindow.lab1375 h 2887385612654527 42 285541679303912382058957291647859620817932572760053232532109173646952201279232105621540826248385328181238124909549414514688 142770839651956490330835539292733660194867214247652254859339119982675554257792319154034830705426920728634565267082644784831 [20034574275306342,23428010497982913,28495958378133260,36883835409176509]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1866 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab708 FermatRank62Midwindow.lab1836) : False:=by
  exact _c.finish FermatRank62Midwindow.lab708 FermatRank62Midwindow.lab1836 h 2887385612654527 43 8714040506100841737639077503901965967344133690187171402957433277800054970679690723313623847912149907874698636155682816 4357020253050433267080983923514359387510797166322974409901546664146530626006136923451218935642311234314435951679705893 [15111140518345159,16805050715164709,19043951238854308,22141277415556563,26707820767115682]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1864 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab708 FermatRank60Midwindow.lab1375) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1334745081479167∈X
  · exact n1865 _c _card _cover (admitChoice h (req 1334745081479167 hp) (FermatRank60Midwindow.kill1334745081479167 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1866 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1868 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1437 FermatRank62Midwindow.lab1887) : False:=by
  exact _c.finish FermatRank62Midwindow.lab1437 FermatRank62Midwindow.lab1887 h 2887385612654527 43 234095179554139531136784418590463843072566092458955951258227496042283171006798658139642511207897833295314944 117047589777070106903085153651109384815152368471986841813598683036556234930383380706305975471975060100610881 [14745194275445355,16343237212796905,18439096825101788,21308306897370679,25475741404680857]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1869 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s436 FermatRank62Midwindow.lab1828) : False:=by
  exact _c.finish FermatWindowSuccessorSieve.s436 FermatRank62Midwindow.lab1828 h 2887385612654527 44 7144017930729355808617688555617182710954775770842161598456649659493504974572712955921707495358210244608 3572008965364690997190165128896536254623230261827170445539056385627064555787564127418942876383239054043 [12004110525751702,12955408846060074,14128365761651329,15610668977017317,17543283814999314,20168163474731128]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1867 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s436 FermatRank62Midwindow.lab1887) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1334745081479167∈X
  · exact n1868 _c _card _cover (admitChoice h (req 1334745081479167 hp) (FermatRank60Midwindow.kill1334745081479167 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1869 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1863 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s436 FermatRank60Midwindow.lab1375) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n1864 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1867 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1855 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s436 FermatRank60Midwindow.lab1379) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980794302729343∈X
  · exact n1856 _c _card _cover (admitChoice h (req 980794302729343 hp) (FermatRank60Midwindow.kill980794302729343 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1863 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1839 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s436 FermatRank60Midwindow.lab1383) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828652498124287∈X
  · exact n1840 _c _card _cover (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1855 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1809 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s436 FermatRank60Midwindow.lab1537) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n1810 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1839 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1797 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s436 FermatRank60Midwindow.lab1538) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n1798 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1809 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1795 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s436 FermatRank60Midwindow.lab1539) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:245191092879871∈X
  · exact n1796 _c _card _cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1797 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1793 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s436 FermatRank60Midwindow.lab1540) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:207163569995743∈X
  · exact n1794 _c _card _cover (admitChoice h (req 207163569995743 hp) (FermatRank60Midwindow.kill207163569995743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1795 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1791 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s436 FermatRank60Midwindow.lab1541) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:207163124531071∈X
  · exact n1792 _c _card _cover (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1793 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1789 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s436 FermatRank60Midwindow.lab1542) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:180458904744991∈X
  · exact n1790 _c _card _cover (admitChoice h (req 180458904744991 hp) (FermatRank60Midwindow.kill180458904744991 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1791 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1787 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s436 FermatRank60Midwindow.lab1543) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:166840907614207∈X
  · exact n1788 _c _card _cover (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1789 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1785 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s436 FermatWindowSuccessorSieve.s1289) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:103581759832063∈X
  · exact n1786 _c _card _cover (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1787 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1783 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s436 FermatWindowSuccessorSieve.s1290) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:70369817919487∈X
  · exact n1784 _c _card _cover (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1785 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1872 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab123 FermatRank60Midwindow.lab1187) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1874 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab208 FermatRank60Midwindow.lab1496) : False:=by
  exact upper_fail h _c.high (by decide +kernel)

end FermatRank70Nonminimal
#print axioms FermatRank70Nonminimal.n1874
