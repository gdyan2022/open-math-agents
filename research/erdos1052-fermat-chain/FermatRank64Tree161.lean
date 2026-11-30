import BinaryChildSieveSets05
import BinaryChildSieveSets12
import BinaryChildSieveSets22
import BinaryRank56Clash08
import BinaryRank56Clash10
import BinaryRank56Clash11
import BinaryRank56Clash12
import FermatMiddleSixteen
import FermatOrdinaryCountContext
import FermatRank60Clash01
import FermatRank62Sets00
import FermatRank62Sets01
import FermatRank62Sets03
import FermatRank62Sets11
import FermatRank62Sets14
import FermatRank62Sets16
import FermatRank64NineGate
import FermatRank64Sets00
import FermatRank64Sets02
import FermatRank64Sets03
import FermatRank64Sets04
import FermatRank64Sets06
import FermatRank64Sets07
import FermatRank64Tree159
import FermatRank64Tree160

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank64Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5191 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab297 FermatRank62Midwindow.lab896) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n5192 c card cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5193 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5189 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab297 FermatRank62Midwindow.lab1141) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:828648012613111∈X
  · exact n5190 c card cover (admitChoice h (req 828648012613111 hp) (FermatRank60Midwindow.kill828648012613111 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5191 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5197 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1343 FermatRank62Midwindow.lab1343) : False:=by
  exact c.finish FermatRank62Midwindow.lab1343 FermatRank62Midwindow.lab1343 h 3000000000000001 32 1065669600338244707932042637940467466194282098236684391072891798202828428628815654055218202174504440165941999543288980952869653791932385345628453398904832 532834800169122819663375275327946587443314025256564328609124494871582272016915272637730750987977700219475933987855187791069078032887026206258180012797003 [36613292861891197,57336673478749705,144694876121907965]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5198 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab286 lab286) : False:=by
  exact c.finish lab286 lab286 h 3000000000000001 33 873666208886624671910544226407971149163893927381515420149725743845861752441410080662954013257594225813176862282566785426587788877880098816 436833104443313075875378443040022698252844842610315753813623069545386555694963878577517489910926540962488762135145740144529428966971145653 [19482498614794096,23520858105938955,30180266304057345,43238387168466975]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5196 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab286 FermatRank62Midwindow.lab1343) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n5197 c card cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5198 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5200 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab541 lab541) : False:=by
  exact c.finish lab541 lab541 h 3000000000000001 33 2081385938160634195179770777227475519910707223118524201314241793364899274665655574326598051122078984699105467857986290923573542562367940128180573044736 1040692969080319263040906527206493614649581676096579004844736406910040073684505347811255288014317745286502511816678773845604223519438819400701425129931 [15859452670323191,18312454094316148,21921895085204386,27757782231722111]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5201 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab226 lab226) : False:=by
  exact c.finish lab226 lab226 h 3000000000000001 34 1706379314231688812325281692203068650710730326917022304979933093448948735237129063794832057143738722291361059145638252786304275152109568 853189657115846880930013889705921945004191687996202891427014191130013885017004819671416895082565703182343688067169404533428006625660981 [11721686918097120,12854105989318012,14324468846089342,16310583890491456,19141527274742444]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5199 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab226 lab541) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n5200 c card cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5201 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5195 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab226 FermatRank62Midwindow.lab1343) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:828652498124287∈X
  · exact n5196 c card cover (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5199 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5204 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab570 lab570) : False:=by
  exact c.finish lab570 lab570 h 3000000000000001 33 86303627717645275406242175838349630787317086341130742677214722473145939866498534655512462526012854656393890687210030404563107818709137653850177536 43151813858822727492747341009277247509837901731593315220336954499908741138082981203751848730654173776502413036410741694130984173587844509718265523 [15859402881656864,18312385638413363,21921793819614722,27757614461432228]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5205 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab249 lab249) : False:=by
  exact c.finish lab249 lab249 h 3000000000000001 34 70754165472399274623154443148604488691196853960533199471273017158355335901439051449585485647905024413291644958480979247875089235968 35377082736199739926800633013650055525248758158237196693593515349848443998436522584182594555564615673717197794462873711465495780173 [11721660520174855,12854073282513567,14324426959479429,16310527831505687,19141447493735335]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5203 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab249 lab570) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n5204 c card cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5205 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5206 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s484 lab338) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s484 lab338 h 1219767446077951 35 138191729438279833248348521774618141974993855391666405217330111637412765432498147362471651656064500807210244059533162593506033664 69095864719140200427934908411617232037466035117464123051797550528514887004286338070785293384151329114239317908223900419930307021 [8521223466708854,10342007144761813,13372588816578684,19418581146395351,37436096834300793,3636638725862542734]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5202 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s484 lab570) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:828652498124287∈X
  · exact n5203 c card cover (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5206 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5194 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s484 FermatRank62Midwindow.lab1343) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:828648012613111∈X
  · exact n5195 c card cover (admitChoice h (req 828648012613111 hp) (FermatRank60Midwindow.kill828648012613111 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5202 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5188 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s484 FermatRank62Midwindow.lab1347) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n5189 c card cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5194 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5186 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s484 FermatRank62Midwindow.lab1351) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163124531071∈X
  · exact n5187 c card cover (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5188 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5184 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s484 FermatWindowSuccessorSieve.s883) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n5185 c card cover (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5186 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5209 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab314 FermatRank62Midwindow.lab1143) : False:=by
  exact c.finish FermatRank62Midwindow.lab314 FermatRank62Midwindow.lab1143 h 828648012613111 34 35376542932993262292316169386659015295682416201210795127556559290858410467649645816867070413820465385579758334978786456419593879552 17688271466496721552672107089880068989610892991458661835645957803304888747102730209592099433542398661331196456625222293932177899853 [6652189129999000,8452188153375040,11862706668508524,20794980149869268,105648913477827259]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5210 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab38 FermatRank62Midwindow.lab1130) : False:=by
  exact c.finish FermatRank62Midwindow.lab38 FermatRank62Midwindow.lab1130 h 828648012613111 35 65893946090700593390159624417608632325534552710523447259434609284360726303699697958057877447121712166033235071187441156096 32946973045350582141719685993930828847853819666479830339537651978433976810328294587207259534385137627968308587806356947277 [4039788512126650,4559453002021603,5279788931002542,6344844463583820,8079902762330584,11407300287444624]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5208 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab38 FermatRank62Midwindow.lab1143) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n5209 c card cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5210 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5212 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab138 FermatRank62Midwindow.lab1134) : False:=by
  exact c.finish FermatRank62Midwindow.lab138 FermatRank62Midwindow.lab1134 h 828648012613111 35 251365455973436711846006868048128632833612643091291226423014104020541100706862251121741781033026550926335277828931584 125682727986720051498050196603486368289289857808166674005213135140984058512082811809806944836683986357407340620077107 [2594338415120089,2767798696566909,2979053099405650,3241963869824457,3578116792659392,4023070797643809]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5214 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab57 lab545) : False:=by
  exact c.finish lab57 lab545 h 828648012613111 35 1054303137451209494242553990681738117208552843368375156150953748549771620859195167328926039153947394656531761138999058497536 527151568725612530676986707817069554330967878512334972403856143614079397183274318943639590923116339915595000707545773262387 [2370421128016567,2507647621809211,2671688619739890,2871254613273739,3119286929859678,3435881501702395]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5215 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s223 lab633) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s223 lab633 h 828648012613111 36 1963792624792474311296928656626004944012598774150712706429797687660477349272361336888607664320519929111994358038528 981896312396255142053864608031244776331319285126297081728577264044193325386694552452078700640174194267230630200883 [1965276911067258,2045438627811962,2137765229453632,2245253190228057,2371971145034533,2523586532401623,2708236478594965]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5213 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s223 FermatRank62Midwindow.lab1345) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n5214 c card cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5215 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5211 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s223 FermatRank62Midwindow.lab1349) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163124531071∈X
  · exact n5212 c card cover (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5213 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5207 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s223 FermatWindowSuccessorSieve.s881) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n5208 c card cover (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5211 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5183 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s223 FermatWindowSuccessorSieve.s883) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369817919487∈X
  · exact n5184 c card cover (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5207 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5141 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s223 FermatWindowSuccessorSieve.s890) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369549481983∈X
  · exact n5142 c card cover (admitChoice h (req 70369549481983 hp) (FermatRank56Midwindow.kill70369549481983 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5183 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5139 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s223 FermatWindowSuccessorSieve.s905) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4764716586241∈X
  · exact n5140 c card cover (admitChoice h (req 4764716586241 hp) (FermatRank56Midwindow.kill4764716586241 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5141 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5220 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab54 FermatRank62Midwindow.lab1167) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5224 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab172 FermatRank62Midwindow.lab1165) : False:=by
  exact upper_fail h c.high (by decide +kernel)

end FermatRank64Midwindow
#print axioms FermatRank64Midwindow.n5224
