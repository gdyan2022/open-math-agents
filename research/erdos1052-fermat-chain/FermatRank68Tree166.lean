import BinaryChildSieveSets12
import BinaryChildSieveSets31
import BinaryRank56Clash11
import BinaryRank56Clash12
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank60Clash00
import FermatRank60Clash01
import FermatRank60Clash02
import FermatRank60Sets18
import FermatRank60Sets19
import FermatRank62Sets01
import FermatRank62Sets02
import FermatRank62Sets04
import FermatRank62Sets05
import FermatRank62Sets09
import FermatRank62Sets10
import FermatRank62Sets11
import FermatRank62Sets12
import FermatRank64NineGate
import FermatRank64Sets10
import FermatRank66Sets00
import FermatRank66Sets01
import FermatRank66Sets03
import FermatRank66Sets04
import FermatRank66Sets05
import FermatRank68Sets01
import FermatRank68Sets02
import FermatRank68Sets03
import FermatRank68Sets05
import FermatRank68Tree163
import FermatRank68Tree164
import FermatRank68Tree165

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank68Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5374 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab297 FermatRank66Midwindow.lab297) : False:=by
  exact _c.finish FermatRank66Midwindow.lab297 FermatRank66Midwindow.lab297 h 3000000000000001 39 236622574813765047748795055035822199090095339994910170496449798888628082076984606366254479111151211159731151439899486341115388202294706176 118311287406883314897796022008934795966014842753295400617204488207284155599157397726035072429705224484096676038492822360838597610897711949 [5833127335613933,5981786662898749,6146910776145034,6331395371731482,6538857462070071,6773874890535771,7042328073227363,7351898768905184,7712817037398126,8139013498314453]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5375 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab131 FermatRank66Midwindow.lab131) : False:=by
  exact _c.finish FermatRank66Midwindow.lab131 FermatRank66Midwindow.lab131 h 3000000000000001 40 193989908137491928465240647378369007681859972436167001890215808200280481494467054560823049932442559031369155820449890828288 96994954068746692255290069940875172138389469864516947480327760472339353072534838591419424737349064246460943122609738334899 [5329227129839445,5437475989607341,5556276790201449,5687251465160261,5832372308031726,5994061976164233,6175329821344229,6379960934624264,6612783323181429,6880053680151807,7190028067527411]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5373 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab131 FermatRank66Midwindow.lab297) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n5374 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5375 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5377 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab159 FermatRank66Midwindow.lab428) : False:=by
  exact _c.finish lab159 FermatRank66Midwindow.lab428 h 2887385612654527 40 1848613865732539435537461367467360930391369843710235707003514053817406891226442237236363118055868837185399620624214737039963970330427392 924306932866276840045538366495046457941061587252049982179511676250387799671804165887860940024499484843998356155482173979539100221145339 [5191075594642611,5299490439216975,5418613534728787,5550113799837859,5696025966792180,5858856621466052,6041729399431630,6248587312689145,6484480273518343,6755982829182587,7071816520717022]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5378 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s503 lab450) : False:=by
  exact _c.finish FermatWindowSuccessorSieve.s503 lab450 h 2887385612654527 41 1515546157324155691134692557643507872514531034657554702267311001564691261675523863756430077597207492432571529847264772096 757773078662084305856077284398406036444525211820715206554934656933141408193647479896555564673664099428770593653726742789 [4809180753181205,4890557567966459,4979130774889272,5075899132875663,5182055184079779,5299034648050361,5428581735801757,5572836709817560,5734455061766810,5916772480828432,6124037542986632,6361746936711152]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5376 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s503 FermatRank66Midwindow.lab428) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n5377 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5378 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5372 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s503 FermatRank66Midwindow.lab444) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980794302729343∈X
  · exact n5373 _c _card _cover (admitChoice h (req 980794302729343 hp) (FermatRank60Midwindow.kill980794302729343 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5376 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5368 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s503 FermatRank66Midwindow.lab447) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980756872896511∈X
  · exact n5369 _c _card _cover (admitChoice h (req 980756872896511 hp) (FermatRank60Midwindow.kill980756872896511 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5372 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5356 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s503 FermatRank64Midwindow.lab874) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828652498124287∈X
  · exact n5357 _c _card _cover (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5368 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5344 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s503 FermatRank60Midwindow.lab1505) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n5345 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5356 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5324 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s503 FermatRank60Midwindow.lab1510) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n5325 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5344 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5312 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s503 FermatRank60Midwindow.lab1515) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:245191092879871∈X
  · exact n5313 _c _card _cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5324 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5290 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s503 FermatRank60Midwindow.lab1520) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:207163124531071∈X
  · exact n5291 _c _card _cover (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5312 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5278 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s503 FermatRank60Midwindow.lab1527) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:180458904744991∈X
  · exact n5279 _c _card _cover (admitChoice h (req 180458904744991 hp) (FermatRank60Midwindow.kill180458904744991 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5290 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5276 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s503 FermatWindowSuccessorSieve.s1259) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:103581759832063∈X
  · exact n5277 _c _card _cover (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5278 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5383 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab939 FermatRank62Midwindow.lab939) : False:=by
  exact _c.finish FermatRank62Midwindow.lab939 FermatRank62Midwindow.lab939 h 3000000000000001 38 15143613714873643816973039573324521917884298105223182442802407453465497645113826425079064143214031304028335251979434138860271864724315963392 7571806857436845894549735527661509896813129704286806400722643139419556892638256863228743180556245131873330118135071240735308982764176736197 [11995660062872529,13053545249148807,14393403931711157,16145308945185085,18533872470424160,21983209583094879,27401662787467691,37148927259550716,59862833233248770]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5384 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab382 FermatRank62Midwindow.lab382) : False:=by
  exact _c.finish FermatRank62Midwindow.lab382 FermatRank62Midwindow.lab382 h 3000000000000001 39 12415164680420448685925091295934855766911149577016113046006679054544291387371548053964605667391604057486729263383070004740096 6207582340210249096570828141559302831525510715479909040743713002637835376670345207574848739880682221249320879405126728447547 [9780219049495754,10398687273547093,11141309477529495,12049641521209648,13186113942520448,14649021840716620,16602597850552136,19343442293995728,23467530856798391,30375417458023034]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5382 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab382 FermatRank62Midwindow.lab939) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n5383 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5384 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5386 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab769 FermatRank62Midwindow.lab769) : False:=by
  exact _c.finish FermatRank62Midwindow.lab769 FermatRank62Midwindow.lab769 h 3000000000000001 39 28207178627836785869622676769875962134235162483943966110800220544385719383347456203920886187281517878227560318968136122189968572416 14103589313918487718445881895656499873390596437393653507874701283172771311341991081297973416768717675770407487843728504693944287173 [5803111327096488,5949399296908630,6111796858691262,6293120112367481,6496882143357692,6727522874828454,6990736303969251,7293946916021233,7647021140122050,8063361253516868]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5387 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab103 FermatRank62Midwindow.lab103) : False:=by
  exact _c.finish FermatRank62Midwindow.lab103 FermatRank62Midwindow.lab103 h 3000000000000001 40 23125046268888653602311557710049405259846056954965205948812289265066928020439200203799839443325258898524063198609408 11562523134444413986756624246696639792710410365314901435308546020492036348786616457932349079314937818637872362059323 [5304785662920883,5411384652350692,5528322476679733,5657179910207651,5799877293788427,5958770887177920,6136784003354632,6337588511044410,6565860819764864,6827650624640660,7130924950659055]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5385 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab103 FermatRank62Midwindow.lab769) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n5386 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5387 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5381 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab103 FermatRank62Midwindow.lab939) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n5382 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5385 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5391 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab977 FermatRank62Midwindow.lab977) : False:=by
  exact _c.finish FermatRank62Midwindow.lab977 FermatRank62Midwindow.lab977 h 3000000000000001 38 242297819437978301071568633173192350686148769683570919084838519255447962321821222801265026291424500864453364031670946221764349835589055414272 121148909718989711550775542926523678292952637867823975360809425068097934182081734563830057427153368175316192764520984358845129414386176637157 [8205945725725314,8609746377561768,9081456250762707,9639779056466712,10310981392774157,11133145205288464,12163653088582148,13493189754956702,15274000732809066]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5392 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab430 FermatRank62Midwindow.lab430) : False:=by
  exact _c.finish FermatRank62Midwindow.lab430 FermatRank62Midwindow.lab430 h 3000000000000001 39 198642634886727178974801460734957692270578393232257808736106864872708662197944768863433690678265664919787668214129120075841536 99321317443364130849863544860210972631216075543836124854320677861064004016823002166525017741185541130905897818022058212916507 [7155153240867632,7425814624217631,7734193983109353,8088766092032296,8500750180362444,8985318746182825,9563507006433931,10265347420137589,11135256064442636,12241814945255697]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5390 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab430 FermatRank62Midwindow.lab977) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n5391 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5392 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5393 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab229 FermatRank62Midwindow.lab854) : False:=by
  exact _c.finish FermatRank62Midwindow.lab229 FermatRank62Midwindow.lab854 h 1219767446077951 40 370000740302218457636984923360790484157536911279443295180996628241070848327027203260797431093204142376385011177750528 185000370151110894439257031488462839834227832274806409094768519429487032968888346591527251057649591471413926713031963 [4442796921996641,4765681774215115,5160462784259768,5654161885136718,6289281971374120,7136746566842689,8324423264256740,10108625965428008,13089485871862780,19078310527092851,37264607930655985]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5389 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab229 FermatRank62Midwindow.lab977) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n5390 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5393 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5396 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab61 FermatRank66Midwindow.lab378) : False:=by
  exact _c.finish FermatRank66Midwindow.lab61 FermatRank66Midwindow.lab378 h 1219767446077951 39 49660658721681794743700365183739423067644598308064452184026716218177165549486192215858422669566416229946917053532280018960384 24830329360841099582892241046720543281175130978240233941105810737861140295671884750778184439559739810343293796848481190029339 [4788971142302230,5188504352093771,5688758937441281,6333315627873757,7195134919870339,8406333258042447,10233379343273975,13306095775014212,19557318317419412,39202568219149168]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5398 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab120 lab291) : False:=by
  exact _c.finish lab120 lab291 h 1219767446077951 39 3178282158187634863596823371759323076329254291716124939777709837963338595167116301814939050852250638716602691426065921213464576 1589141079093830954511636128011000799830051863472196903860611672362185181283924251492134778359228863861973297446756415432493827 [4583141049877303,4941726961452302,5385898857230322,5950449920846763,6691988791301118,7709215854980706,9190978149768909,11549640253459865,15890748235441428,26525380528578185]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5400 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab139 lab317) : False:=by
  exact _c.finish lab139 lab317 h 1219767446077951 39 49660658721681794743700365183739423067644598308064452184026716218177165549486192215858422669566416229946917053532280018960384 24830329360841108665210501240557524383826596014488474346177370654049231271514313906733051847335222598546599136594556946086707 [4583120092426936,4941701955103132,5385868350841890,5950411649573797,6691939004098298,7709147838171286,9190878544247419,11549478050255556,15890431280935316,26524467959723779]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5401 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab320 lab199) : False:=by
  exact _c.finish FermatRank62Midwindow.lab320 lab199 h 1219767446077951 40 387973896263139021435159102997964242715973424281753532687708720454509105855360876686393927105987626796460289480720937648128 193986948131571359232514717762096254683850211070420051045438518075242759572932703575034746871656849886395551223368275641477 [4197682029853296,4478002575723021,4816582153405931,5233688891833470,5760225825073410,6445759359388313,7375114107140766,8706504313736941,10772809894860974,14414495193532803,22543093218942217]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5399 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab320 lab317) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980794302729343∈X
  · exact n5400 _c _card _cover (admitChoice h (req 980794302729343 hp) (FermatRank60Midwindow.kill980794302729343 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5401 _c _card _cover (exclude h req hp (by decide +kernel))

end FermatRank68Midwindow
#print axioms FermatRank68Midwindow.n5399
