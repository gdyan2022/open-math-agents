import BinaryChildSieveSets19
import BinaryRank56Clash08
import BinaryRank56Clash09
import BinaryRank56Clash10
import BinaryRank56Clash11
import BinaryRank56Clash12
import BinaryRank56Sets08
import BinaryRank56Sets10
import BinaryRank56Sets20
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank58Sets00
import FermatRank58Sets01
import FermatRank60Clash01
import FermatRank60Sets00
import FermatRank60Sets09
import FermatRank62Clash00
import FermatRank62Sets00
import FermatRank62Sets01
import FermatRank62Sets14
import FermatRank64NineGate
import FermatRank66Sets00
import FermatRank66Sets02
import FermatRank68Sets00
import FermatRank68Sets02
import FermatRank68Sets03
import FermatRank70Sets00
import FermatRank70Sets02
import FermatRank70Tree003
import FermatRank70Tree014

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank70Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n152 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set340 FermatRank56Midwindow.set803) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:7674622441183∈X
  · exact n153 _c _card _cover (admitChoice h (req 7674622441183 hp) (FermatRank56Midwindow.kill7674622441183 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n154 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n150 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set340 FermatRank56Midwindow.set804) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:5639340757447∈X
  · exact n151 _c _card _cover (admitChoice h (req 5639340757447 hp) (FermatRank56Midwindow.kill5639340757447 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n152 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n521 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab0 FermatRank56Midwindow.set434) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n529 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab43 FermatRank58Midwindow.lab43) : False:=by
  exact _c.finish FermatRank58Midwindow.lab43 FermatRank58Midwindow.lab43 h 3000000000000001 38 1848557451805684583300796749722998845584545902952308765161958277426857823228262071816416881238266176850125608676556343910801149240803328 924278725902847597296569967544463326352597295147979487080063730534916887443109330023709058678718864154107303588675405972031396549887591 [6619851842431641,6843011181467825,7095493216361396,7383483765650301,7715040170951328,8100857001042727,8555441189462286,9098977014040465,9760404606755297]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n530 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab74 FermatRank68Midwindow.lab74) : False:=by
  exact _c.finish FermatRank68Midwindow.lab74 FermatRank68Midwindow.lab74 h 3000000000000001 39 1515499907584472732767760659894088013416683653754808800647778086216249311060506041346366866642245334084468836032539787264 757749953792241337328255736264655536195570127919284214147347892704718872993175281999629667335428897776669541956349471641 [5944996758383934,6102648333468330,6278133379107794,6474659274344634,6696251585535349,6948032732636922,7236622873845938,7570730477084899,7962046256488008,8426639300908538]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n528 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab74 FermatRank58Midwindow.lab43) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n529 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n530 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n532 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab217 FermatRank68Midwindow.lab217) : False:=by
  exact _c.finish FermatRank68Midwindow.lab217 FermatRank68Midwindow.lab217 h 3000000000000001 39 149706075958889614964926600523473024879392232707222789177794454433013275704286042192106396712113446941484974032577843437076742144 74853037979445327493610356109920304698188669655108097838356849828940172106378426441324911327759154820613276086241744890020706031 [5613857506183120,5745595828856369,5891318158241351,6053375895703459,6234678927657355,6438871900747884,6670581761152620,6935772598653879,7242266289114652,7600526947432428]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n533 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab19 FermatRank66Midwindow.lab19) : False:=by
  exact _c.finish FermatRank66Midwindow.lab19 FermatRank66Midwindow.lab19 h 3000000000000001 40 122733293498080706500642429253957107356829531483121097773273577445016559160812454878716892916166339222734081359872 61366646749040829880350712671763734129621963050791188434934363627252111077631184076306692069093776968315111992081 [5150044516806305,5246455742462269,5351919338346686,5467773042457002,5595631833135955,5737463674614922,5895691531519523,6073332932954417,6274194264849365,6503146579183084,6766525821222753]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n531 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab19 FermatRank68Midwindow.lab217) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n532 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n533 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n527 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab19 FermatRank58Midwindow.lab43) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828648012613111∈X
  · exact n528 _c _card _cover (admitChoice h (req 828648012613111 hp) (FermatRank60Midwindow.kill828648012613111 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n531 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n535 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab71 FermatRank66Midwindow.lab233) : False:=by
  exact _c.finish FermatRank68Midwindow.lab71 FermatRank66Midwindow.lab233 h 1219767446077951 40 189437488448059091595970082486761001677085456719351100080972260777031163882563255168295858330280666760558604504067473408 94718744224030335418395598197080836775528091827588202921921744979463153998736026194908307621567848649317574903907998481 [4798191280654514,5188484159674087,5674336809315928,6295740426684023,7118618481255473,8259913267393560,9948780681444970,12703663699682788,17999294966900730,32358439377149123,217091461619852595]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n536 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab80 FermatRank68Midwindow.lab173) : False:=by
  exact _c.finish FermatRank62Midwindow.lab80 FermatRank68Midwindow.lab173 h 1219767446077951 41 15341661687260088312580303656744638419603691435390137221659197180627069895101556859839611614520792402841760169984 7670830843630117361020735515059539897058460367006360368928168555674255064496833192649212830194780977691801144521 [4296225969021194,4585351659297136,4934458463990295,5364371815245739,5906819717295175,6612641825392486,7568730724339451,8936877401033153,11056637910831588,14781938565274356,23048745051026888,57126839031984428]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n534 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab80 FermatRank66Midwindow.lab233) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828648012613111∈X
  · exact n535 _c _card _cover (admitChoice h (req 828648012613111 hp) (FermatRank60Midwindow.kill828648012613111 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n536 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n526 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab80 FermatRank58Midwindow.lab43) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:562956395855863∈X
  · exact n527 _c _card _cover (admitChoice h (req 562956395855863 hp) (FermatRank60Midwindow.kill562956395855863 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n534 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n538 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab4 FermatRank62Midwindow.lab1152) : False:=by
  exact _c.finish FermatRank68Midwindow.lab4 FermatRank62Midwindow.lab1152 h 828648012613111 41 3835415421815022078145075914186159604900922858847534305414799295156767473775389214959902903630198100710440042496 1917707710907536560599901312598862259629598400609280215183523211104937857096917838244324338199799025163898368169 [3080772362397963,3305357337929889,3579695636997899,3922379824600159,4362584553030349,4948844095924727,5768304394480981,6994652868704818,9031023359759107,13075709556409346,24989904914138819,889787673094007269]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n539 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab55 FermatRank68Midwindow.lab254) : False:=by
  exact _c.finish FermatRank62Midwindow.lab55 FermatRank68Midwindow.lab254 h 828648012613111 42 479426927726877759768134489273269950612615357355941788176849911894595934221923651869987862953774762588805005312 239713463863442495886765677548750923043847052729497867748218675030226198367518919349041165166138823322878925729 [2784280411800521,2954336935904934,3156785498672090,3401855276559032,3704589234825650,4088053364425734,4589508338656474,5273314013048271,6261040321465499,7813198380076229,10607134374521733,17126575818153750,49729190585719435]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n537 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab55 FermatRank62Midwindow.lab1152) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:562956395855863∈X
  · exact n538 _c _card _cover (admitChoice h (req 562956395855863 hp) (FermatRank60Midwindow.kill562956395855863 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n539 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n525 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab55 FermatRank58Midwindow.lab43) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:180458904238303∈X
  · exact n526 _c _card _cover (admitChoice h (req 180458904238303 hp) (FermatRank62Midwindow.kill180458904238303 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n537 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n542 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab3 FermatRank62Midwindow.lab1153) : False:=by
  exact _c.finish lab3 FermatRank62Midwindow.lab1153 h 828648012613111 41 3657737180533430174012256540475997548008845194671186738409804625660674546981229033431914237623403645239296 1828868590266746947968272446348574947120985871714278989267890868504702264975675871886566537007956080972399 [2353463522589914,2466950944425059,2598689820366453,2753468050481571,2937908684738306,3161442343762433,3437971262831698,3788876031081118,4248825387269631,4877998609141464,5790839587455454,7235021931247952]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n543 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab79 lab233) : False:=by
  exact _c.finish FermatRank62Midwindow.lab79 lab233 h 828648012613111 42 457217147566678771751532067559499693501105649333898342301225578207584318372653629178989279702925455654912 228608573783343774581790370524830653076664464806313327160791747571112216939402391064769592862299361535159 [2187788392673555,2278957257145084,2383236450589843,2503673010174692,2644337503917951,2810793198296012,3010849341855401,3255821827561381,3562750358319240,3958541365221363,4488318397461515,5233980928123870,6361257124538748]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n541 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab79 FermatRank62Midwindow.lab1153) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:562956395855863∈X
  · exact n542 _c _card _cover (admitChoice h (req 562956395855863 hp) (FermatRank60Midwindow.kill562956395855863 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n543 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n544 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab48 FermatRank62Midwindow.lab1149) : False:=by
  exact _c.finish FermatRank60Midwindow.lab48 FermatRank62Midwindow.lab1149 h 562956395855863 43 14288035861458711617235377111234365421909551541684323196913299318987009949145425911843414990716420489216 7144017930729532543740961321574728018006461199864707973773300470858472962155960904129555775822663514591 [1738153488298196,1829064321605390,1935219800029088,2060805360479588,2211692939527883,2396385587904621,2627677077305225,2925749035052251,3324403401518255,3884884769788454,4730822084158969,6154798593849497,9056756879156581,18220220986290422]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n540 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab48 FermatRank62Midwindow.lab1153) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:180458904238303∈X
  · exact n541 _c _card _cover (admitChoice h (req 180458904238303 hp) (FermatRank62Midwindow.kill180458904238303 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n544 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n524 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab48 FermatRank58Midwindow.lab43) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:103581759832063∈X
  · exact n525 _c _card _cover (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n540 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n545 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab18 FermatRank60Midwindow.lab758) : False:=by
  exact lower_fail h _c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n523 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab18 FermatRank58Midwindow.lab43) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:70369817919487∈X
  · exact n524 _c _card _cover (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n545 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n546 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set342 FermatRank60Midwindow.lab755) : False:=by
  exact lower_fail h _c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n522 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set342 FermatRank58Midwindow.lab43) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:70369549481983∈X
  · exact n523 _c _card _cover (admitChoice h (req 70369549481983 hp) (FermatRank56Midwindow.kill70369549481983 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n546 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n520 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set342 FermatRank56Midwindow.set434) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:7674622441183∈X
  · exact n521 _c _card _cover (admitChoice h (req 7674622441183 hp) (FermatRank56Midwindow.kill7674622441183 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n522 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n553 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab1 FermatWindowSuccessorSieve.s780) : False:=by
  exact _c.finish lab1 FermatWindowSuccessorSieve.s780 h 828648012613111 40 757749953792236366383880329947044006708341826877404400323889043108124655530253020673183433321122667042234418016269893632 378874976896124246347229965936692061824178650168960320905905253849028046874276425576082653888857891152579993838733458857 [2499523490902121,2635800277582761,2796280607104346,2988040920949401,3221214143106279,3510839650452769,3880241955662621,4367647281008501,5040346269648370,6028799983997369,7623500436669283]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n554 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab56 lab232) : False:=by
  exact _c.finish FermatRank62Midwindow.lab56 lab232 h 828648012613111 41 94718744224029545797985041243380500838542728359675550040486130388515581941281627584147929165140333380279302252033736704 47359372112015614919585561324880351243396296947287942312535816081889803478500895280184470117147440072937403617386725537 [2306041292387699,2413622231787798,2538101337719297,2683799340822041,2856647253900383,3065013612446802,3321100079577430,3643419915089748,4061485138702383,4625399274687662,5427611146458593,6659634620837947]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n552 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab56 FermatWindowSuccessorSieve.s780) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:562956395855863∈X
  · exact n553 _c _card _cover (admitChoice h (req 562956395855863 hp) (FermatRank60Midwindow.kill562956395855863 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n554 _c _card _cover (exclude h req hp (by decide +kernel))

end FermatRank70Midwindow
#print axioms FermatRank70Midwindow.n552
