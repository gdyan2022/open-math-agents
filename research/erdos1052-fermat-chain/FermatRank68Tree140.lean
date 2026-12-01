import BinaryChildSieveClash01
import BinaryChildSieveSets12
import BinaryChildSieveSets25
import BinaryRank56Clash11
import BinaryRank56Clash12
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank60Clash00
import FermatRank60Clash02
import FermatRank60Sets00
import FermatRank60Sets05
import FermatRank60Sets12
import FermatRank60Sets13
import FermatRank62Sets04
import FermatRank62Sets07
import FermatRank62Sets09
import FermatRank62Sets11
import FermatRank62Sets18
import FermatRank64NineGate
import FermatRank64Sets04
import FermatRank64Sets08
import FermatRank66Sets01
import FermatRank66Sets04
import FermatRank68Extra0617
import FermatRank68Tree139

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank68Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4531 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab594 FermatRank60Midwindow.lab1008) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n4532 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4535 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4540 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1507 FermatRank62Midwindow.lab1507) : False:=by
  exact _c.finish FermatRank62Midwindow.lab1507 FermatRank62Midwindow.lab1507 h 3000000000000001 39 112828714511347143478490707079503848536940649935775864443200882177542877533389824815683544749126071512910241275872544488759874289664 56414357255673806155669245372643137232841086804588836335361206084653683254218537430817243489012964220595721893753451371518308243741 [9385690202263734,9942624592111381,10605988526986202,11409512819620807,12402865758643140,13662326785234017,15311364930903339,17563806987091132,20825004211138183,25968139776347218]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4541 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab347 FermatRank64Midwindow.lab347) : False:=by
  exact _c.finish FermatRank64Midwindow.lab347 FermatRank64Midwindow.lab347 h 3000000000000001 40 3525897328479598233702834596234495266779395310492995763850027568048214922918432025490110773410189734778445039871017015273746071552 1762948664239807663521266532687343875115599303985513752622693082585063178411652669930988729766289002188749006110587731071974140309 [8250926713392095,8638625780734452,9088139995447189,9615533834314442,10242966140481992,11001882957048136,11938452566088432,13123323301879241,14670328259313925,16775433847394565,19807118918103596]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4539 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab347 FermatRank62Midwindow.lab1507) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959903∈X
  · exact n4540 _c _card _cover (admitChoice h (req 1443671237959903 hp) (FermatRank60Midwindow.kill1443671237959903 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4541 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4543 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab691 FermatRank64Midwindow.lab691) : False:=by
  exact _c.finish FermatRank64Midwindow.lab691 FermatRank64Midwindow.lab691 h 3000000000000001 40 92500185075554614409246230840197621039384227819860823795249157060267712081756800815199357773301035594096252794437632 46250092537777537303005665362163258300463856334799558398943568549621411311387792847919023450249407970857856697560291 [8040055219030340,8401991109113535,8819931380153724,9307964864859715,9885338650848528,10579056626872531,11428224897910764,12491686992088854,13862274150819043,15695485633402470,18273107574382339]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4544 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s499 FermatWindowSuccessorSieve.s499) : False:=by
  exact _c.finish FermatWindowSuccessorSieve.s499 FermatWindowSuccessorSieve.s499 h 3000000000000001 41 2890630783611081700288944713756175657480757119370650743601536158133366002554900025474979930415657362315507899826176 1445315391805549041857797030701774228835555676137919614647648262211175906988445153835768495808533827826044462001259 [7233887309696232,7498450600010985,7798281222617282,8140934678790932,8536290648362132,8997521130718007,9542586504048835,10196628923475549,10995960732015157,11995042944096747,13279442462646972,14991739377615869]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4542 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s499 FermatRank64Midwindow.lab691) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959903∈X
  · exact n4543 _c _card _cover (admitChoice h (req 1443671237959903 hp) (FermatRank60Midwindow.kill1443671237959903 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4544 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4538 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s499 FermatRank62Midwindow.lab1507) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n4539 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4542 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4530 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s499 FermatRank60Midwindow.lab1008) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828652498124287∈X
  · exact n4531 _c _card _cover (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4538 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4522 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s499 FermatRank60Midwindow.lab1015) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n4523 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4530 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4514 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s499 FermatRank60Midwindow.lab1023) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:207163124531071∈X
  · exact n4515 _c _card _cover (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4522 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4512 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s499 FermatRank60Midwindow.lab1036) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:152470918411831∈X
  · exact n4513 _c _card _cover (admitChoice h (req 152470918411831 hp) (FermatRank60Midwindow.kill152470918411831 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4514 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4510 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s499 FermatRank60Midwindow.lab1045) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:103582970397343∈X
  · exact n4511 _c _card _cover (admitChoice h (req 103582970397343 hp) (FermatRank60Midwindow.kill103582970397343 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4512 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4508 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s499 FermatWindowSuccessorSieve.s1018) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:103581759832063∈X
  · exact n4509 _c _card _cover (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4510 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4506 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s499 FermatWindowSuccessorSieve.s1021) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:76235434510093∈X
  · exact n4507 _c _card _cover (admitChoice h (req 76235434510093 hp) (FermatWindowSuccessorSieve.kill76235434510093 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4508 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4549 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab980 FermatRank60Midwindow.lab980) : False:=by
  exact _c.completeState row4549 (by simpa only [same4549] using h) (close4549)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4550 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab902 FermatRank62Midwindow.lab902) : False:=by
  exact _c.completeState row4550 (by simpa only [same4550] using h) (close4550)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4548 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab902 FermatRank60Midwindow.lab980) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959903∈X
  · exact n4549 _c _card _cover (admitChoice h (req 1443671237959903 hp) (FermatRank60Midwindow.kill1443671237959903 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4550 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4552 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1501 FermatRank62Midwindow.lab1501) : False:=by
  exact _c.completeState row4552 (by simpa only [same4552] using h) (close4552)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4553 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab435 FermatRank60Midwindow.lab435) : False:=by
  exact _c.completeState row4553 (by simpa only [same4553] using h) (close4553)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4551 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab435 FermatRank62Midwindow.lab1501) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959903∈X
  · exact n4552 _c _card _cover (admitChoice h (req 1443671237959903 hp) (FermatRank60Midwindow.kill1443671237959903 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4553 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4547 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab435 FermatRank60Midwindow.lab980) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n4548 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4551 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4556 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab964 FermatRank60Midwindow.lab964) : False:=by
  exact _c.finish FermatRank60Midwindow.lab964 FermatRank60Midwindow.lab964 h 3000000000000001 39 3206736008339186218449306988101039302103526488622023344416467126016218434963089264592319002006072127617743187718701056 1603368004169601524725914687142140052173403868367146148904386517214209947616640565277346496889548649225632689444265217 [7430496440059851,7730952196049956,8075123580147931,8473299915352279,8939274489712808,9491974926350731,10158097278161387,10976547201569335,12006321269568456,13341398133767707]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4557 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab144 FermatRank66Midwindow.lab144) : False:=by
  exact _c.finish FermatRank66Midwindow.lab144 FermatRank66Midwindow.lab144 h 3000000000000001 40 100210500260599569326540843378157478190735202769438229513014597688006826092596539518509968812689753988054474616209408 50105250130300082354513378334402840804303347223430635039894287130213840275907911805521567172142963243390261841884633 [6732512469316704,6954369484859202,7204267153204874,7487880205409709,7812525371802034,8187801589804061,8626555081637915,9146379399719531,9772031627742042,10539491519231903,11503133490282783]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4555 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab144 FermatRank60Midwindow.lab964) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959903∈X
  · exact n4556 _c _card _cover (admitChoice h (req 1443671237959903 hp) (FermatRank60Midwindow.kill1443671237959903 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4557 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4559 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab330 FermatRank66Midwindow.lab330) : False:=by
  exact _c.finish FermatRank66Midwindow.lab330 FermatRank66Midwindow.lab330 h 3000000000000001 40 2628973267527466456338765022998096877419680571499203959331573421068661332058492218881282897067773001728 1314486633763741205089840786310165120638692784926348499734098269508528311232025842152618697177387917567 [6591449121948640,6800188709731988,7034690021995599,7300035802280944,7602740008117409,7951289715644346,8356953416685045,8835022123246809,9406780146844254,10102760414037584,10968380151193258]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4560 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab57 FermatRank60Midwindow.lab57) : False:=by
  exact _c.finish FermatRank60Midwindow.lab57 FermatRank60Midwindow.lab57 h 3000000000000001 41 82155414610233326760586406968690527419365017859350123729111669408395666626827881840040090533367906304 41077707305116941112701418707748208353656674515032715182638979815019550177720780760710722059280799783 [6064060043740617,6222955966498150,6399233292314196,6595909025223088,6816741291276342,7066471797701594,7351170141120373,7678733636418414,8059631293276843,8508043404242056,9043666039500535,9694681808498129]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4558 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab57 FermatRank66Midwindow.lab330) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959903∈X
  · exact n4559 _c _card _cover (admitChoice h (req 1443671237959903 hp) (FermatRank60Midwindow.kill1443671237959903 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4560 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4554 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab57 FermatRank60Midwindow.lab964) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n4555 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4558 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4546 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab57 FermatRank60Midwindow.lab980) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n4547 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4554 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4564 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab334 FermatRank60Midwindow.lab989) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4566 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab739 FermatRank62Midwindow.lab1510) : False:=by
  exact upper_fail h _c.high (by decide +kernel)

end FermatRank68Midwindow
#print axioms FermatRank68Midwindow.n4566
