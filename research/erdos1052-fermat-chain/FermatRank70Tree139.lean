import BinaryRank56Clash12
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank60Clash01
import FermatRank60Clash02
import FermatRank60Clash03
import FermatRank60Sets04
import FermatRank60Sets11
import FermatRank62Sets03
import FermatRank62Sets05
import FermatRank62Sets18
import FermatRank62Sets24
import FermatRank64NineGate
import FermatRank68Sets00
import FermatRank68Sets01
import FermatRank68Sets04
import FermatRank68Sets05
import FermatRank70Links0269
import FermatRank70Sets00
import FermatRank70Sets01
import FermatRank70Sets02
import FermatRank70Sets03
import FermatRank70Sets04
import FermatRank70Sets05
import FermatRank70Sets06

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank70Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4505 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab198 FermatRank62Midwindow.lab1465) : False:=by
  exact _c.finish lab198 FermatRank62Midwindow.lab1465 h 1334745081479167 42 18274667475450392451773266665463015732347684656643406882054987113404940881870854759778612879896661003599239994211162528940032 9137333737725282348674818182089304891041335385930901406373644408874584071506810257982271255102994427150662209082202284582483 [4456056580062905,4725588909677407,5046070259116385,5433454650817483,5911133471088775,6514841077718518,7302033285408623,8371349391857126,9907567682619120,12301895432773740,16551951969121733,26180221482624044,68982444332434356]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4506 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab409 lab297) : False:=by
  exact _c.finish FermatRank62Midwindow.lab409 lab297 h 1334745081479167 43 14982091491464929992754202789789685956644229917373180880526559746706122944435114120937120717305461330900156416 7491045745732541743657274831574310321973690648916310106705347438618882056407193033747577282800624136659465133 [4197086415812658,4422916909107161,4687434451138806,5001511551788786,5380515939252394,5846901543541961,6434825074869053,7198912501045943,8232294482410178,9707790208244761,11986335024853021,15968634445473552,24706674711801797,59345427981859505]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4504 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab409 FermatRank62Midwindow.lab1465) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n4505 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4506 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4508 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab94 FermatRank62Midwindow.lab1474) : False:=by
  exact _c.finish FermatRank68Midwindow.lab94 FermatRank62Midwindow.lab1474 h 1219767446077951 43 14288035861458711617235377111234365421909551541684323196913299318987009949145425911843414990716420489216 7144017930729445759979196800953869768566438787326709960537521563527415544148780683423403640935981327661 [3415098625196546,3567995281531685,3743783626445029,3948020673696854,4188220430393460,4474798549767073,4822622642677559,5253675483427780,5801889818289496,6522545556555848,7512189605393522,8955979214931612,11259610610874335,15516905733481644]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4510 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab173 FermatRank68Midwindow.lab339) : False:=by
  exact _c.finish lab173 FermatRank68Midwindow.lab339 h 1334745081479167 43 34039220726956413037652646499617054559938022227293638292802473741406464729217541887943843155906835577635541547483136 17019610363478427400937849775010307809132564591128458801885856237637245933140938662971026629756973506484292288996947 [3313275305871417,3434490594761308,3571527805910910,3727701021345261,3907319360060683,4116090727745671,4361739521855801,4654983382384414,5011138587036094,5452882842791509,6015281903703855,6755586446635736,7774072973490632,9263814019113544]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4512 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab294 lab294) : False:=by
  exact _c.finish lab294 lab294 h 3000000000000001 43 914434295133357543503064135118999387002211298667796684602451156415168636745307258357978559405850911309824 457217147566684737848317032864716067190478803570720867715312196266163501432170271641163520759942553053399 [3295343346576596,3303085762474363,3311245040750095,3319855779478161,3328956514356351,3338590295289705,3348805367345535,3359655978807037,3371203344890504,3383516803271558,3396675207486983,3410768617372255,3425900363129434,3442189583055921]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4513 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab362 FermatRank60Midwindow.lab362) : False:=by
  exact _c.completeState row4513 (by simpa only [same4513] using h) (close4513)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4511 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab362 lab294) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1334745081479167∈X
  · exact n4512 _c _card _cover (admitChoice h (req 1334745081479167 hp) (FermatRank60Midwindow.kill1334745081479167 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4513 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4509 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab362 FermatRank68Midwindow.lab339) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n4510 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4511 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4507 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab362 FermatRank62Midwindow.lab1474) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828652498124287∈X
  · exact n4508 _c _card _cover (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4509 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4503 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab362 FermatRank60Midwindow.lab946) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n4504 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4507 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4516 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab58 FermatRank68Midwindow.lab416) : False:=by
  exact _c.finish FermatRank68Midwindow.lab58 FermatRank68Midwindow.lab416 h 1219767446077951 43 3745522872866232498188550697447421489161057479343295220131639936676530736108778530234280179326365332725039104 1872761436433140479438063208437026730576333044557951216612983442645726587618928964362632619976583050467872941 [3323466743669269,3465784431586205,3628755238910520,3817226665777601,4037691983155702,4299053456068031,4613853719894914,5000348479700308,5486177340337627,6115282337956328,6962006209590414,8162880893756072,9998851105112931,13154849543999114]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4518 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab88 lab314) : False:=by
  exact _c.finish lab88 lab314 h 1219767446077951 43 239713463863438879884067244636634975306307678677970894088424955947297967110961825934993931476887381294402502656 119856731931721034519990261962511789135333126768328026391089699406701746450511611422560976063649068061674574213 [3232102545757636,3364251087467965,3514975697603150,3688489328622273,3890383085469552,4128239947407893,4412608520491209,4758609930968641,5188716517841474,5737837187698553,6463302091609126,7466306760049324,8943789085927506,11336737101870852]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4520 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab112 lab320) : False:=by
  exact _c.finish lab112 lab320 h 1219767446077951 43 3745522872866232498188550697447421489161057479343295220131639936676530736108778530234280179326365332725039104 1872761436433141164447719903840205715451474980612198862753757684055517802516033317908546390022753176977598933 [3232093092551470,3364240601591144,3514963971925775,3688476093922136,3890367984771045,4128222496299164,4412588043523196,4758585455327810,5188686586379430,5737799509227991,6463252834348742,7466238974623241,8943688680978118,11336570405132206]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4522 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab178 lab510) : False:=by
  exact _c.finish lab178 lab510 h 1334745081479167 43 35692709912989047757369661455982452602241571595006654066513646705869025159904013202692603281048166022654765613693676814336 17846354956494764872750062330284193927386586123837704657858205226201487675443752694517986530709387655917428237268238990413 [3184282826184070,3292924733959649,3415126400883065,3553595416888371,3711811636060291,3894323650212802,4107193201347284,4358681469553519,4660346141008445,5028867896161845,5489242638700722,6080700507592870,6868520158151540,7969951992324277]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4524 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab295 lab506) : False:=by
  exact _c.finish lab295 lab506 h 2887385612654527 43 958853855453755519536268978546539901225230714711883576353699823789191868443847303739975725907549525177610010624 479426927726884267723694604655949354050466558999574419167095666435096172695963795905444243726244071700247995721 [3167716451322928,3175055980218589,3182790164053669,3190951713860507,3199577058397803,3208706887762677,3218386795261680,3228668038904907,3239608449366341,3251273518365558,3263737710730366,3277086055674564,3291416089161716,3306840241175678]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4526 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab478 lab478) : False:=by
  exact _c.finish lab478 lab478 h 3000000000000001 43 122735166259517139616891523529305831067574112011860769420883643264984897426180509267982010056256002405400443879424 61367583129759427562790089484791802045504653306280615040011333221364667900514459384391554163248525375488583075731 [3076412369147329,3078279183475155,3080239497562773,3082300516269129,3084470204219761,3086757388667107,3089171879526670,3091724610030885,3094427802254031,3097295162794763,3100342115227292,3103586077642089,3107046795820899,3110746745506640]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4527 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab282 FermatRank62Midwindow.lab282) : False:=by
  exact _c.completeState row4527 (by simpa only [same4527] using h) (close4527)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4525 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab282 lab478) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:2887385612654527∈X
  · exact n4526 _c _card _cover (admitChoice h (req 2887385612654527 hp) (FermatRank60Midwindow.kill2887385612654527 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4527 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4523 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab282 lab506) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1334745081479167∈X
  · exact n4524 _c _card _cover (admitChoice h (req 1334745081479167 hp) (FermatRank60Midwindow.kill1334745081479167 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4525 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4521 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab282 lab510) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n4522 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4523 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4519 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab282 lab513) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980794302729343∈X
  · exact n4520 _c _card _cover (admitChoice h (req 980794302729343 hp) (FermatRank60Midwindow.kill980794302729343 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4521 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4517 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab282 FermatRank68Midwindow.lab477) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980756872896511∈X
  · exact n4518 _c _card _cover (admitChoice h (req 980756872896511 hp) (FermatRank60Midwindow.kill980756872896511 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4519 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4515 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab282 FermatRank62Midwindow.lab1998) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n4516 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4517 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4530 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab68 FermatRank68Midwindow.lab417) : False:=by
  exact _c.finish lab68 FermatRank68Midwindow.lab417 h 1219767446077951 43 3572008965364677904308844277808591355477387885421080799228324829746752487286356477960853747679105122304 1786004482682366249873858515495807839166168763023405173436558360215016643093158384433187620528008970797 [2813355633401428,2903678626523925,3004855650083737,3118968251045331,3248666580098344,3397377774957550,3569613234615860,3771434238622023,4011180054251751,4300649071224353,4657099863550937,5106823104434230,5691939552016293,6484425811927990]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4532 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab210 lab379) : False:=by
  exact _c.finish lab210 lab379 h 1334745081479167 43 8509805181739103259413161624904263639984505556823409573200618435351616182304385471985960788976708894408885386870784 4254902590869618309089728312494603458277691796843892613392791491395716742487990644799276698742239078443901358459219 [2743888781974330,2814639431545708,2892870177358346,2979833474364905,3077077917921146,3186541269987718,3310680902749478,3452660479880926,3616623351746749,3808103599787671,4034662990652083,4306913299731551,4640226524336204,5057741196889901]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4534 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab298 lab378) : False:=by
  exact _c.finish lab298 lab378 h 1443671237959933 43 228608573783339385875766033779749846750552824666949171150612789103792159186326814589494639851462727827456 114304286891671492294339054392789657551730627672819515568891901776237901820614181006443332665891432484823 [2731579015291804,2790858579372479,2855858452786270,2927448600476260,3006684817774955,3094861147868755,3193581102610334,3304856056476684,3431243730420546,3576047210702240,3743607800272308,3939747717363457,4172460434552857,4453026890187461]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4535 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab39 lab333) : False:=by
  exact lower_fail h _c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4533 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab39 lab378) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1334745081479167∈X
  · exact n4534 _c _card _cover (admitChoice h (req 1334745081479167 hp) (FermatRank60Midwindow.kill1334745081479167 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4535 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4531 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab39 lab379) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n4532 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4533 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4529 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab39 FermatRank68Midwindow.lab417) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828652498124287∈X
  · exact n4530 _c _card _cover (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4531 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4538 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab96 lab315) : False:=by
  exact _c.finish lab96 lab315 h 1219767446077951 43 228608573783339385875766033779749846750552824666949171150612789103792159186326814589494639851462727827456 114304286891671481797150616545004821617423397438155974413306119400840347794188284238268289740142908086021 [2747608168716972,2832069046353488,2926414556750853,3032487778366603,3152620367589020,3289805944524958,3447952956858274,3632263041407361,3849814102221944,4110490138011817,4428524862266366,4825190253824814,5333760541440796,6009367351309297]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatRank70Midwindow
#print axioms FermatRank70Midwindow.n4538
