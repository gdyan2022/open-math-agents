import BinaryRank56Clash12
import FermatMiddleSixteen
import FermatRank60Clash02
import FermatRank60Clash03
import FermatRank60Sets06
import FermatRank60Sets14
import FermatRank62Sets08
import FermatRank62Sets13
import FermatRank62Sets14
import FermatRank62Sets17
import FermatRank62Sets18
import FermatRank62Sets19
import FermatRank62Sets21
import FermatRank64NineGate
import FermatRank70NonminimalExtra023
import FermatRank70NonminimalTree057
import FermatVariableOrdinaryContext

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank70Nonminimal
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1914 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1468 FermatRank60Midwindow.lab1170) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n1915 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1916 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1918 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1577 FermatRank62Midwindow.lab1577) : False:=by
  exact _c.finish FermatRank62Midwindow.lab1577 FermatRank62Midwindow.lab1577 h 3000000000000001 41 1197666882338592370111864577454449662050870209342438956829237690451219610575170208391610952309787472192883391500616958659142877184 598833441169296644883814367006286982556250696049393466631772596169018780196671934129433700114783024549614893280431923423373773447 [53394263473047746,92051487944312308,385352324589771775]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1919 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1096 FermatRank62Midwindow.lab1096) : False:=by
  exact _c.finish FermatRank62Midwindow.lab1096 FermatRank62Midwindow.lab1096 h 3000000000000001 42 598833441169296185055932288727224831025435104671219478414618845225609805287585104195805476154893736096441695750308479329571438592 299416720584648529841426348099951075717293756967685897976702773779371331801689426772292157037408028016751166881974171378514900653 [28756266177346889,36372736841473583,50385158919189777,84681132672587701]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1917 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1096 FermatRank62Midwindow.lab1577) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n1918 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1919 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1913 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1096 FermatRank60Midwindow.lab1170) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1334745081479167∈X
  · exact n1914 _c _card _cover (admitChoice h (req 1334745081479167 hp) (FermatRank60Midwindow.kill1334745081479167 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1917 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1922 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1756 FermatRank62Midwindow.lab1756) : False:=by
  exact _c.finish FermatRank62Midwindow.lab1756 FermatRank62Midwindow.lab1756 h 3000000000000001 41 32174287423934861047730411544066347779378148019237229539068121780056200950888663421545876044187173494561293960327725056 16087143711967444012845521556406681056715945688842767370505281208247958592578814888972576599903347865420163842616603899 [48897164704055064,79182662054061701,226971476498434765]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1923 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1443 FermatRank62Midwindow.lab1443) : False:=by
  exact _c.finish FermatRank62Midwindow.lab1443 FermatRank62Midwindow.lab1443 h 3000000000000001 42 16087143711967430523865205772033173889689074009618614769534060890028100475444331710772938022093586747280646980163862528 8043571855983727578031894828818588427870936155899584831609371932669544188108246376359364591640462868787365368563445801 [27429952450312341,34228289782326550,46269186025678791,73422419653332643]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1921 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1443 FermatRank62Midwindow.lab1756) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n1922 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1923 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1925 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1545 FermatRank62Midwindow.lab1545) : False:=by
  exact _c.finish FermatRank62Midwindow.lab1545 FermatRank62Midwindow.lab1545 h 3000000000000001 42 981881330076137116935132188234446648540592896094886155367069146119879179409444074143856080450048019243203551035392 490940665038069337934627765139540224814180190856563740900421272598949194760122533593741596296559363477800008722297 [26453340937068962,32685787407516410,43429426845585990,66360257362663379]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1926 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab501 FermatRank60Midwindow.lab501) : False:=by
  exact _c.finish FermatRank60Midwindow.lab501 FermatRank60Midwindow.lab501 h 3000000000000001 43 490940665038068558467566094117223324270296448047443077683534573059939589704722037071928040225024009621601775517696 245470332519034838999330912923146033628463962548081893662964048383407685456588594907676868329669874181561876606803 [18856509369968986,21571135679699334,25407244499615159,31240734256568817,41180668602917751]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1924 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab501 FermatRank62Midwindow.lab1545) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n1925 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1926 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1920 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab501 FermatRank62Midwindow.lab1756) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1334745081479167∈X
  · exact n1921 _c _card _cover (admitChoice h (req 1334745081479167 hp) (FermatRank60Midwindow.kill1334745081479167 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1924 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1912 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab501 FermatRank60Midwindow.lab1170) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n1913 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1920 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1898 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab501 FermatRank60Midwindow.lab1174) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828652498124287∈X
  · exact n1899 _c _card _cover (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1912 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1931 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1481 FermatRank62Midwindow.lab1481) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1932 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1386 FermatRank62Midwindow.lab1386) : False:=by
  exact _c.completeState row1932 (by simpa only [same1932] using h) (close1932)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1930 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1386 FermatRank62Midwindow.lab1481) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1334745081479167∈X
  · exact n1931 _c _card _cover (admitChoice h (req 1334745081479167 hp) (FermatRank60Midwindow.kill1334745081479167 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1932 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1934 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1451 FermatRank62Midwindow.lab1451) : False:=by
  exact _c.finish FermatRank62Midwindow.lab1451 FermatRank62Midwindow.lab1451 h 3000000000000001 41 527143525153748763406015062737983042017331577147182768768092107244440796379359861498607633107962650534892240246009447317504 263571762576874563601972437486265895665763404692548859214978778222883041431620873447632880845768059222522340639179405922209 [59409036611227223,112108450846428389,1662118361525449387]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1935 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab656 FermatRank62Midwindow.lab656) : False:=by
  exact _c.finish FermatRank62Midwindow.lab656 FermatRank62Midwindow.lab656 h 3000000000000001 42 16087143711967430523865205772033173889689074009618614769534060890028100475444331710772938022093586747280646980163862528 8043571855983726839346655790925790516452576903781092177138756432584888730013872097625726855309428924155900155448191227 [29180092929867270,37070387061762257,51768491621262241,88770036946378385]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1933 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab656 FermatRank62Midwindow.lab1451) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1334745081479167∈X
  · exact n1934 _c _card _cover (admitChoice h (req 1334745081479167 hp) (FermatRank60Midwindow.kill1334745081479167 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1935 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1929 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab656 FermatRank62Midwindow.lab1481) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n1930 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1933 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1939 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1484 FermatRank62Midwindow.lab1484) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1940 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1422 FermatRank62Midwindow.lab1422) : False:=by
  exact _c.completeState row1940 (by simpa only [same1940] using h) (close1940)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1938 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1422 FermatRank62Midwindow.lab1484) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1334745081479167∈X
  · exact n1939 _c _card _cover (admitChoice h (req 1334745081479167 hp) (FermatRank60Midwindow.kill1334745081479167 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1940 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1942 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1456 FermatRank62Midwindow.lab1456) : False:=by
  exact _c.finish FermatRank62Midwindow.lab1456 FermatRank62Midwindow.lab1456 h 3000000000000001 41 8236617580527324428218985355280985031520805892924730762001439175694387443427497835915744267311916414607691253843897614336 4118308790263665056441069137009937510118674587700358480672414111395577079471389547991813335180760772063406629411962997169 [59405687147571944,112096225872443728,1659366552663724678]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1943 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab692 FermatRank62Midwindow.lab692) : False:=by
  exact _c.finish FermatRank62Midwindow.lab692 FermatRank62Midwindow.lab692 h 3000000000000001 42 251361620499491101935393840188018342026391781400290855773969701406689069928817682980827156595212292926260109065060352 125680810249745731869681932563508232263948688483271624541472588432523111804331025375128074033054576486530949974440107 [29179304086273400,37069082893286598,51765884700965956,88762175393790915]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1941 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab692 FermatRank62Midwindow.lab1456) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1334745081479167∈X
  · exact n1942 _c _card _cover (admitChoice h (req 1334745081479167 hp) (FermatRank60Midwindow.kill1334745081479167 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1943 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1937 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab692 FermatRank62Midwindow.lab1484) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n1938 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1941 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1946 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1471 FermatRank62Midwindow.lab1471) : False:=by
  exact _c.finish FermatRank62Midwindow.lab1471 FermatRank62Midwindow.lab1471 h 3000000000000001 41 78490296800941989567651156948054813052165830039466079474760921281411128398654354777152615370574231777632805945384433002685587599130624 39245148400471029708985189326960278777690557044120633629972408708060171991707115368137563151174975299605052954447809963570825939588809 [46071402460228195,71866230141127033,174687105355863974]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1947 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1174 FermatRank62Midwindow.lab1174) : False:=by
  exact _c.finish FermatRank62Midwindow.lab1174 FermatRank62Midwindow.lab1174 h 3000000000000001 42 2395333764677184740223729154908899324101740418684877913658475380902439221150340416783221904619574944385766783001233917318285754368 1197666882338594333243241979486908957452109236042006334378036641846682131022388845461613603397292491392062872937971496924599231027 [25623353402251459,31398463440475409,41132668232138679,61020476733325213]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1945 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1174 FermatRank62Midwindow.lab1471) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1334745081479167∈X
  · exact n1946 _c _card _cover (admitChoice h (req 1334745081479167 hp) (FermatRank60Midwindow.kill1334745081479167 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1947 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1949 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1446 FermatRank62Midwindow.lab1446) : False:=by
  exact _c.finish FermatRank62Midwindow.lab1446 FermatRank62Midwindow.lab1446 h 3000000000000001 42 64348574847869722095460823088132695558756296038474459078136243560112401901777326843091752088374346989122587920655450112 32174287423934916057763062062685668958935428469454871847227452562049229207780329548294797402353241313913714205475624759 [24564974909036462,29787461590332437,38347795820451134,54948818051828482]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatRank70Nonminimal
#print axioms FermatRank70Nonminimal.n1949
