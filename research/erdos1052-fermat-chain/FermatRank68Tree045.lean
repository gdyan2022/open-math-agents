import BinaryRank56Clash12
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank60Clash00
import FermatRank60Clash01
import FermatRank60Clash02
import FermatRank60Sets04
import FermatRank60Sets18
import FermatRank62Sets03
import FermatRank62Sets05
import FermatRank62Sets11
import FermatRank62Sets15
import FermatRank62Sets16
import FermatRank62Sets24
import FermatRank64NineGate
import FermatRank64Sets02
import FermatRank64Sets03
import FermatRank64Sets04
import FermatRank64Sets09
import FermatRank64Sets10
import FermatRank66Sets00
import FermatRank66Sets01
import FermatRank66Sets03
import FermatRank66Sets04
import FermatRank66Sets05
import FermatRank68Sets01
import FermatRank68Sets02
import FermatRank68Sets03
import FermatRank68Sets04
import FermatRank68Sets05
import FermatRank68Tree044

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank68Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1492 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1223 FermatRank62Midwindow.lab1223) : False:=by
  exact _c.finish FermatRank62Midwindow.lab1223 FermatRank62Midwindow.lab1223 h 3000000000000001 39 2127386372259637582676894758852380516031399496061624064058192367026197541538873979602981810065344862372724855537664 1063693186129825587399186671358635725518416511812370629463720544728650562862233711505993584222885138692827513185241 [6104129414150193,6274992473001192,6465761112419177,6680128994790362,6922763891171187,7199651467705832,7518595726049154,7889966222416695,8327846752811428,8851861905117130]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1493 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab260 FermatRank64Midwindow.lab260) : False:=by
  exact _c.finish FermatRank64Midwindow.lab260 FermatRank64Midwindow.lab260 h 3000000000000001 40 1744091776756339290346321144966270964194095029046025194833734405991450174448276311519458091054661632 872045888378175931704787831586641482853942489609960420649014861459615643322059287433545542178826791 [5548661424667856,5672221878460935,5808373301392956,5959143568944219,6127020735673439,6315091419643912,6527232320220228,6768380297397208,7044921369106080,7365264551621938,7740711828853196]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1491 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab260 FermatRank62Midwindow.lab1223) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n1492 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1493 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1495 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab382 FermatRank64Midwindow.lab382) : False:=by
  exact _c.finish FermatRank64Midwindow.lab382 FermatRank64Midwindow.lab382 h 3000000000000001 40 4155051508319604653665810075883555695373827140745359500113656966848042073318113241412073847783876684321728233472 2077525754159818107502402881574085602100808975220070927366847030652592568592725875786506689244458695275922106457 [5266001558282946,5370005322634024,5484015371940207,5609548753317583,5748445501388530,5902959427907689,6075881360034760,6270709214448082,6491887077829468,6745148328209216,7038019749297954]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1496 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab276 FermatRank62Midwindow.lab276) : False:=by
  exact _c.finish FermatRank62Midwindow.lab276 FermatRank62Midwindow.lab276 h 3000000000000001 41 3406429251477225176457658486262247976941591853605517958659637511702051121969289670936441584091136 1703214625738626922013666508670045522827857349350932439237759831214227988168283669607625197200807 [4871832558399525,4949030529039265,5032869992840387,5124246545813189,5224224389175889,5334077966082616,5455346577938913,5589906959547960,5740071101923429,5908720200579244,6099491314556756,6317042634320776]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1494 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab276 FermatRank64Midwindow.lab382) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n1495 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1496 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1490 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab276 FermatRank62Midwindow.lab1223) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828652498124287∈X
  · exact n1491 _c _card _cover (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1494 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1486 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab276 FermatRank62Midwindow.lab1286) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n1487 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1490 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1500 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab243 FermatRank64Midwindow.lab747) : False:=by
  exact _c.finish lab243 FermatRank64Midwindow.lab747 h 1443671237959933 39 557681573169630434473251899664598437994535189495578378648470779861715528329166580509044063617769763601835584530065391616 278840786584817095583487577633143955316446237847499179517048381582462995476586205703778252227338829993766407206736408921 [5789554048278189,6287651814975396,6914707609408615,7728249523279563,8826000232954006,10388411316630124,12789709969372036,16953455886274216,25944846820793961,59741462627286615]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1501 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab196 lab366) : False:=by
  exact _c.finish FermatRank64Midwindow.lab196 lab366 h 1443671237959933 40 457203194726013806928546010226038135637696847294241228674494472124222714530568945406956821821433218859008 228601597363008630800467921205380882406797395938214697776307605832023525978224983576295277298770471394471 [5293737213075958,5682298284659910,6158092921157442,6754212095896974,7522906291418649,8551798952519733,9999918678173754,12189044686482756,15883489144112190,23449457444383382,47670976739466127]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1499 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab196 FermatRank64Midwindow.lab747) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n1500 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1501 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1504 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab286 FermatRank66Midwindow.lab286) : False:=by
  exact _c.finish FermatRank66Midwindow.lab286 FermatRank66Midwindow.lab286 h 3000000000000001 39 35691620682856347806288121578534300031650252127717016233502129911149793813066661152578820071537264870517477409924185063424 17845810341428300644203336037565716442714034060769436931654473606802337472708317791732904702906236931279527075468846566353 [5491405920824786,5614098896534628,5749502206199948,5899698825996165,6067253177577526,6255358756223746,6468043629610509,6710462123562199,6989318035836402,7313494194678811]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1505 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab114 FermatRank66Midwindow.lab114) : False:=by
  exact _c.finish FermatRank66Midwindow.lab114 FermatRank66Midwindow.lab114 h 3000000000000001 40 29261004462464883643426944654466440680812598226831438635167646215950253729956412506045236596571726006976512 14630502231232557722135278998557196540804797009820478681591210028975983229953827545398169194880205258707503 [5049335283917116,5139354606408350,5237645671264081,5345403500121804,5464064954465281,5595373172966829,5741463771457029,5904981891940508,6089243797861320,6298464134012391,6538082242710198]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1503 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab114 FermatRank66Midwindow.lab286) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n1504 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1505 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1507 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab211 FermatRank66Midwindow.lab433) : False:=by
  exact _c.finish lab211 FermatRank66Midwindow.lab433 h 2887385612654527 40 4356887290387737769322280466129675296832306167934206083191177967669652565071613910226906747013826278139340504141135872 2178443645193886577168066370724439723601616199799487103587039504990256777260764507137001612981566058544284942078669703 [4925121474957532,5015888130927402,5115117772145478,5224051895996327,5344187317129451,5477345358120393,5625764830250016,5792228927690803,5980241400130148,6194275875293054,6440136401181879]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1508 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab405 lab452) : False:=by
  exact _c.finish FermatRank62Midwindow.lab405 lab452 h 2887385612654527 41 3571899958796982866629265704890922934669506619486259599019488063470489957270069885991850170479947022336 1785949979398507402306892948680329931808194691961886084926649635133924956013656330102435844474694303353 [4585383220349655,4653802779128119,4727967673058283,4808633289819099,4896693509603151,4993213968712096,5099475394163986,5217030755683970,5347781663565196,5494082023201306,5658881008724289,5845923930746070]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1506 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab405 FermatRank66Midwindow.lab433) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n1507 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1508 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1502 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab405 FermatRank64Midwindow.lab856) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980756872896511∈X
  · exact n1503 _c _card _cover (admitChoice h (req 980756872896511 hp) (FermatRank60Midwindow.kill980756872896511 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1506 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1498 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab405 FermatRank62Midwindow.lab1921) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n1499 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1502 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1511 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab103 FermatRank66Midwindow.lab387) : False:=by
  exact _c.finish lab103 FermatRank66Midwindow.lab387 h 1219767446077951 40 436022944189084822586580286241567741048523757261506298708433601497862543612069077879864522763665408 218011472094544570051719030023169066059445782389906598965424121428597325655645948290873294980800807 [4039571434715008,4294108036543530,4599157019267376,4971410829103479,5435827354455272,6031468598001577,6823102915199739,7926515577351015,9571057301142991,12284112342485939,17608150395548202]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1512 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab49 lab392) : False:=by
  exact _c.finish FermatRank66Midwindow.lab49 lab392 h 1219767446077951 41 851607312869306294114414621565561994235397963401379489664909377925512780492322417734110396022784 425803656434657877232951924290982524827165737697127557582761535059434645961336524986393185590439 [3690761370484221,3887650559130687,4118632594950186,4393401964912847,4725713599358743,5135757351470563,5654419436371204,6331447373805043,7252441616339108,8578252854706555,10650963021390244,14349216174079965]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1510 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank66Midwindow.lab49 FermatRank66Midwindow.lab387) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828652498124287∈X
  · exact n1511 _c _card _cover (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1512 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1514 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab91 lab298) : False:=by
  exact _c.finish lab91 lab298 h 980756872896511 41 3406429251477225176457658486262247976941591853605517958659637511702051121969289670936441584091136 1703214625738631813089294059962174468756848352629708447661503621160704992770371179866058664913401 [3632369648824353,3895682662593663,4217056849687058,4618075774156222,5132534018971240,5816495366726156,6770253700497098,8192667164758855,10541676205509111,15160047994377929,28409336447758308,419170755870229933]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1515 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab331 lab465) : False:=by
  exact _c.finish FermatRank60Midwindow.lab331 lab465 h 980756872896511 42 6653182131791455422768864230980953079964046589073277263007104515043068597596268888547737468928 3326591065895769274398528974751843175759508047275315126091514858036516601713071628745926278777 [3361566233912282,3573123233680381,3825944555618111,4133407801318820,4515373736182889,5002655126059558,5645773085288049,6533713538731213,7839140057680449,9946980373563179,13925339878461576,24250040969114309,115952037734479568]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1513 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab331 FermatRank66Midwindow.lab440) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828652498124287∈X
  · exact n1514 _c _card _cover (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1515 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1509 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab331 FermatRank62Midwindow.lab1928) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n1510 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1513 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1497 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab331 FermatRank62Midwindow.lab1930) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n1498 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1509 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1485 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab331 FermatRank60Midwindow.lab1442) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:245191092879871∈X
  · exact n1486 _c _card _cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1497 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1518 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab408 FermatRank62Midwindow.lab959) : False:=by
  exact _c.finish FermatRank62Midwindow.lab408 FermatRank62Midwindow.lab959 h 1219767446077951 41 57150399340751725866068251278254766954712105911780153584311809015527839316321118175869602727679152357376 28575199670376139829789258529086227788427291036359125753024439837080830413755010702159988930706109631687 [4231119234037785,4509441000695156,4844449305876801,5255425989921072,5771516133720325,6438959515333292,7335777589490358,8604744237115096,10538147403282895,13842915265286486,20779939564464256,44643189949959136]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1520 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab93 FermatRank62Midwindow.lab1205) : False:=by
  exact _c.finish lab93 FermatRank62Midwindow.lab1205 h 1219767446077951 41 54502868023635602823322535780195967631065469657688287338554200187232817951508634734983065345458176 27251434011818129411267933923486221527401746421410160424363255238722057938582060298270008110334279 [3406433336434388,3566263532931209,3751301191275682,3968020176037548,4225318752012468,4535771704267514,4917747861182078,5399181677951923,6024731870992897,6870500417768134,8077617307354038,9940565465078447]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1521 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab361 lab186) : False:=by
  exact _c.finish FermatRank60Midwindow.lab361 lab186 h 1219767446077951 42 106450914108663286764301827695695249279424745425172436208113672240689097561540302216763799502848 53225457054332348237718707666568651999209845124896559395789089794279613801872174841346103184583 [3171528038402143,3300330166587826,3447333464522051,3616689289460335,3813915344106960,4046508213411015,4324917879015010,4664161038233029,5086621680675987,5627200757500700,6343487329610489,7337772306888149,8810864984726775]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1519 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab361 FermatRank62Midwindow.lab1205) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828652498124287∈X
  · exact n1520 _c _card _cover (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1521 _c _card _cover (exclude h req hp (by decide +kernel))

end FermatRank68Midwindow
#print axioms FermatRank68Midwindow.n1519
