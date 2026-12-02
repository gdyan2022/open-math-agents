import BinaryChildSieveSets05
import BinaryChildSieveSets12
import BinaryChildSieveSets22
import BinaryRank56Clash08
import BinaryRank56Clash10
import BinaryRank56Clash11
import BinaryRank56Clash12
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank60Clash01
import FermatRank62Sets00
import FermatRank62Sets01
import FermatRank62Sets03
import FermatRank62Sets14
import FermatRank62Sets16
import FermatRank64NineGate
import FermatRank64Sets00
import FermatRank64Sets01
import FermatRank64Sets02
import FermatRank64Sets05
import FermatRank64Sets06
import FermatRank64Sets07
import FermatRank66Sets01
import FermatRank66Sets02
import FermatRank68Sets00
import FermatRank68Sets02
import FermatRank70Links0422
import FermatRank70Tree232
import FermatRank70Tree234

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank70Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7536 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s484 FermatRank62Midwindow.lab1351) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:207163124531071∈X
  · exact n7537 _c _card _cover (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7538 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7534 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s484 FermatWindowSuccessorSieve.s883) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:103581759832063∈X
  · exact n7535 _c _card _cover (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7536 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7563 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1143 FermatRank62Midwindow.lab1143) : False:=by
  exact _c.finish FermatRank62Midwindow.lab1143 FermatRank62Midwindow.lab1143 h 3000000000000001 38 532826669879359790492655647344755450085512547034799794416535978813651554836337204206499993116165852806164265087423796143607928581626263072852787905691648 266413334939680716994530841863763217639476948631735347465817204314149720132287242702089981386295817743841331479721581847995773129566492405788820270929483 [12319718729562898,13448908302529153,14889449942576149,16790710000169774,19415782850316700,23275179792495298,29507065899353641,41269905829185115,71801367930278937]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7564 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab80 FermatRank66Midwindow.lab80) : False:=by
  exact _c.finish FermatRank66Midwindow.lab80 FermatRank66Midwindow.lab80 h 3000000000000001 39 436826439000822699378438335763559494877740455199925191685097169146302056914416673377842701167658690380184924901584577030660980300446695424 218413219500412202443099313761421029949720774828847714097080187326599813559863984626529394948841112847820844279296415339469830593789662133 [9988949635806865,10641333344607698,11428049910798946,12395352197688277,13613480209126381,15194527426019360,17329071204513059,20369436960844032,25047514671783342,33174302743632418]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7562 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab80 FermatRank62Midwindow.lab1143) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n7563 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7564 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7566 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab176 FermatRank66Midwindow.lab176) : False:=by
  exact _c.finish FermatRank66Midwindow.lab176 FermatRank66Midwindow.lab176 h 3000000000000001 39 43151155424444212956219290139479083596118319197188949388085692448541223393585668913618755390884374038798159971291000141854584692669194846290837504 21575577712222199064760896482213847617524720735779990481420735858711412563093056510106604750397972090789835980071425271642306637155644784909441203 [9088216491292840,9600959657235081,10208010710195665,10938023591649181,11832568422997328,12954333490971131,14402486565431045,16343727541717486,19081569027420416,23232922964840704]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7567 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab314 FermatRank62Midwindow.lab314) : False:=by
  exact _c.finish FermatRank62Midwindow.lab314 FermatRank62Midwindow.lab314 h 3000000000000001 40 35376542932993262292316169386659015295682416201210795127556559290858410467649645816867070413820465385579758334978786456419593879552 17688271466496721552672107089880068989610892991458661835645957803304888747102730209592099433542398661331196456625222293932177899853 [7826104858822353,8162810672927142,8550022492010645,9000025595465649,9529441257066432,10161324813887880,10928612498884195,11880050003369929,13090971704731561,14684291850632077,16875110980753517]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7565 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab314 FermatRank66Midwindow.lab176) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n7566 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7567 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7561 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab314 FermatRank62Midwindow.lab1143) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828648012613111∈X
  · exact n7562 _c _card _cover (admitChoice h (req 828648012613111 hp) (FermatRank60Midwindow.kill828648012613111 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7565 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7570 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1130 FermatRank62Midwindow.lab1130) : False:=by
  exact _c.finish FermatRank62Midwindow.lab1130 FermatRank62Midwindow.lab1130 h 3000000000000001 39 992467012031673994832962094516969192932383244922011707753941377277768319167824842420406626753817969572105007408976175158485637198437495292821504 496233506015840291020712605401517686971433253151751928051268929896316053483898585597043147871978070712157486966230437730286811001821696757519947 [5875966076671627,6028040101592648,6197094615179375,6386141834349470,6598951213067555,6840303350732949,7116353409768647,7435163412532882,7807502661427688,8248088288055664]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7571 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab70 FermatRank68Midwindow.lab70) : False:=by
  exact _c.finish FermatRank68Midwindow.lab70 FermatRank68Midwindow.lab70 h 3000000000000001 40 813652647660714945529472708261682642396056009828905000696139725197669224654169144812678361623843555115507775734336258900651671552 406826323830360506482817031633319730799393991054429540050690197563958189037937712598493848668603405828713338918274757964206543797 [5364062355319534,5474681923199744,5596161929930421,5730184330012051,5878797295336540,6044520625119392,6230489788508708,6440656193189453,6680071067019517,6955296725537650,7275017304687192]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7569 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab70 FermatRank62Midwindow.lab1130) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n7570 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7571 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7573 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab165 FermatRank68Midwindow.lab165) : False:=by
  exact _c.finish FermatRank68Midwindow.lab165 FermatRank68Midwindow.lab165 h 3000000000000001 40 80375290335052112035861779264135441921871750051507632039646976531560017529103288266097671149083178562667518800666556026515708663815995392 40187645167526371249476754661268169847322678235445727560592923829368558482928277236515324126283501592790257798326184378872516274939189427 [5099444607581663,5192620845472632,5294451769285658,5406201946044369,5529394916493577,5665883067233649,5817941415324540,5988395430422807,6180798234596057,6399680964865097,6650914145064284]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7574 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab38 FermatRank62Midwindow.lab38) : False:=by
  exact _c.finish FermatRank62Midwindow.lab38 FermatRank62Midwindow.lab38 h 3000000000000001 41 65893946090700593390159624417608632325534552710523447259434609284360726303699697958057877447121712166033235071187441156096 32946973045350582141719685993930828847853819666479830339537651978433976810328294587207259534385137627968308587806356947277 [4732323685634076,4801640312663427,4876735381531452,4958362882015224,5047413946180684,5144949514593405,5252242806579104,5370835208176527,5502610798251132,5649897191163789,5815604215636203,6003418096763695]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7572 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab38 FermatRank68Midwindow.lab165) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n7573 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7574 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7568 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab38 FermatRank62Midwindow.lab1130) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828648012613111∈X
  · exact n7569 _c _card _cover (admitChoice h (req 828648012613111 hp) (FermatRank60Midwindow.kill828648012613111 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7572 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7560 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab38 FermatRank62Midwindow.lab1143) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n7561 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7568 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7576 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab138 FermatRank62Midwindow.lab1134) : False:=by
  exact _c.finish FermatRank62Midwindow.lab138 FermatRank62Midwindow.lab1134 h 828648012613111 41 251365455973436711846006868048128632833612643091291226423014104020541100706862251121741781033026550926335277828931584 125682727986720051498050196603486368289289857808166674005213135140984058512082811809806944836683986357407340620077107 [3039082143426390,3256233760666952,3520699117479405,3849832095416542,4270655526722501,4827684957172570,5599816046900390,6741456782428136,8601286671381887,12167993066492361,21783962127500831,138708912356620777]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7578 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab57 FermatRank64Midwindow.lab545) : False:=by
  exact _c.finish FermatRank64Midwindow.lab57 FermatRank64Midwindow.lab545 h 828648012613111 41 1054303137451209494242553990681738117208552843368375156150953748549771620859195167328926039153947394656531761138999058497536 527151568725612530676986707817069554330967878512334972403856143614079397183274318943639590923116339915595000707545773262387 [2776779035676549,2950173672716719,3157450186965325,3409614853262565,3723019884026068,4123057802042874,4651410804439889,5381608466317958,6456625786316563,8196209600860160,11492298172692244,20125128424776613]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7579 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s223 FermatRank64Midwindow.lab633) : False:=by
  exact _c.finish FermatWindowSuccessorSieve.s223 FermatRank64Midwindow.lab633 h 828648012613111 42 1963792624792474311296928656626004944012598774150712706429797687660477349272361336888607664320519929111994358038528 981896312396255142053864608031244776331319285126297081728577264044193325386694552452078700640174194267230630200883 [2292823062911801,2396085249722585,2515017917004273,2653481042996794,2816715734728507,3012022635447099,3249883774313958,3545907369364541,3924397995426708,4425393384048031,5119853218194667,6146654205578474,7819404773479885]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7577 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s223 FermatRank62Midwindow.lab1345) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n7578 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7579 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7575 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s223 FermatRank62Midwindow.lab1349) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:207163124531071∈X
  · exact n7576 _c _card _cover (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7577 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7559 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s223 FermatWindowSuccessorSieve.s881) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:103581759832063∈X
  · exact n7560 _c _card _cover (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7575 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7533 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s223 FermatWindowSuccessorSieve.s883) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:70369817919487∈X
  · exact n7534 _c _card _cover (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7559 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7489 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s223 FermatWindowSuccessorSieve.s890) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:70369549481983∈X
  · exact n7490 _c _card _cover (admitChoice h (req 70369549481983 hp) (FermatRank56Midwindow.kill70369549481983 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7533 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7487 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s223 FermatWindowSuccessorSieve.s905) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:4764716586241∈X
  · exact n7488 _c _card _cover (admitChoice h (req 4764716586241 hp) (FermatRank56Midwindow.kill4764716586241 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7489 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7584 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab54 FermatRank62Midwindow.lab1167) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7588 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab172 FermatRank62Midwindow.lab1165) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7590 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab232 FermatRank64Midwindow.lab550) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7592 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab443 FermatRank64Midwindow.lab443) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7593 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab121 FermatRank64Midwindow.lab121) : False:=by
  exact _c.completeState row7593 (by simpa only [same7593] using h) (close7593)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7591 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab121 FermatRank64Midwindow.lab443) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n7592 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n7593 _c _card _cover (exclude h req hp (by decide +kernel))

end FermatRank70Midwindow
#print axioms FermatRank70Midwindow.n7591
