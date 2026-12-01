import BinaryRank56Clash11
import BinaryRank56Clash12
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank60Clash00
import FermatRank60Clash01
import FermatRank60Sets02
import FermatRank60Sets19
import FermatRank62Sets01
import FermatRank62Sets02
import FermatRank62Sets03
import FermatRank62Sets04
import FermatRank62Sets05
import FermatRank62Sets10
import FermatRank62Sets11
import FermatRank62Sets12
import FermatRank62Sets14
import FermatRank62Sets15
import FermatRank62Sets16
import FermatRank62Sets21
import FermatRank62Sets24
import FermatRank64NineGate
import FermatRank68Sets00
import FermatRank68Sets01
import FermatRank68Sets02
import FermatRank68Sets04
import FermatRank68Sets05
import FermatRank68Tree157

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank68Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5114 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab392 FermatRank62Midwindow.lab392) : False:=by
  exact _c.finish FermatRank62Midwindow.lab392 FermatRank62Midwindow.lab392 h 3000000000000001 39 215200410667537313804588833558722264783520473045332912025269851720293264746230802477385951350241221586489771571540779423760384 107600205333769419050720046086686400752902762858222766619923978943987697570123516431593193632091657689145263792247603652878641 [5506024636280033,5629782295305727,5766398259730232,5917986287193180,6087150297636876,6277135197573096,6492037047181864,6737101722230417,7019158824730514,7347268130791999]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5112 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab392 FermatRank62Midwindow.lab949) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n5113 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5114 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5116 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab90 FermatRank62Midwindow.lab1200) : False:=by
  exact _c.finish lab90 FermatRank62Midwindow.lab1200 h 1219767446077951 39 205231104533707917980755647238466515334625695271809494042653896065037979837637712933908416128388616167535564013996867584 102615552266854926561888258612426551515781600106293468083887624874077818975907401312961927718297371294397559634229227697 [4136135154091247,4413850081303397,4750023310689759,5165284029641156,5691261752401863,6379046418204952,7316875506787139,8671397164820063,10799643860754215,14629603162881966]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5117 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab116 lab175) : False:=by
  exact _c.finish FermatRank62Midwindow.lab116 lab175 h 1219767446077951 40 400842001042398277306163373512629912762940811077752918052058390752027304370386158074039875250759015952217898464837632 200421000521201270304937857866984225209672401551187062307499992513776754636149802543691567930760670619857404137201969 [3760858039571227,3973087997072988,4223999148429892,4525226931337455,4893593482740816,5354360185755760,5947278792959925,6738720732136133,7848439753449518,9516748421999994,12307254580983713]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5115 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab116 FermatRank62Midwindow.lab1200) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828652498124287∈X
  · exact n5116 _c _card _cover (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5117 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5111 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab116 FermatRank62Midwindow.lab1248) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n5112 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5115 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5107 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab116 FermatRank62Midwindow.lab1267) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:207163124531071∈X
  · exact n5108 _c _card _cover (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5111 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5121 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab882 FermatRank62Midwindow.lab882) : False:=by
  exact _c.finish FermatRank62Midwindow.lab882 FermatRank62Midwindow.lab882 h 3000000000000001 38 1001336880931352412343901570418308474319076645964136338179153006179255132262466753531912682149815277168757249756056798843819817143631872 500668440465679436437013982738121687643634760317794375147825044745047227259828578872172291352526184015641483890475390270238190960285231 [5889733617978465,6047163266488150,6222734450132157,6419774728018567,6642478452968258,6896208670015784,7187934641578544,7526881837158142,7925525357032433]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5122 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab268 FermatRank62Midwindow.lab268) : False:=by
  exact _c.finish FermatRank62Midwindow.lab268 FermatRank62Midwindow.lab268 h 3000000000000001 39 820924418134831671923022588953866061338502781087237976170615584260151919350550851735633664513554464670142256055987470336 410462209067418820733144585204114665380558793857755109007737181602717659524023019872113534771672420799017493222040931281 [5363233144902411,5476767159626464,5601760460018055,5740040178303469,5893843687918094,6065940588741784,6259800971321789,6479831826337374,6731716127703515,7022910672364440]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5120 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab268 FermatRank62Midwindow.lab882) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n5121 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5122 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5124 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab57 lab391) : False:=by
  exact _c.finish lab57 lab391 h 1219767446077951 39 205231104533707917980755647238466515334625695271809494042653896065037979837637712933908416128388616167535564013996867584 102615552266854981536677637869432346361305341965756840581902749846391411466572113295216457771184750541407973062813027537 [3913765605659445,4155276418124331,4444353202830440,4796583230499489,5235199488909763,5796423771792181,6540018495357936,7572120511686692,9101049743638951,11599259170297243]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5125 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab170 lab324) : False:=by
  exact _c.finish FermatRank62Midwindow.lab170 lab324 h 980756872896511 40 1603368004169593109224653494050519651051763244311011672208233563008109217481544632296159501003036063808871593859350528 801684002084805653873807465395080597146228583907491712750990855183373606989023293323250959773952882969121423096555791 [3524171731007401,3775205306325719,4081219138558655,4462496725340633,4950697978846239,5598135838827512,6497898979782259,7833195940225161,10021235128143763,14262063790224275,25997034427472460]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5123 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab170 FermatRank62Midwindow.lab1728) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n5124 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5125 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5119 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab170 FermatRank62Midwindow.lab1733) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:245191092879871∈X
  · exact n5120 _c _card _cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5123 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5128 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab440 FermatRank62Midwindow.lab986) : False:=by
  exact _c.finish FermatRank62Midwindow.lab440 FermatRank62Midwindow.lab986 h 1219767446077951 39 3443206570680597020873421336939556236536327568725326592404317627524692235939692839638175221603859545383836345144652470780166144 1721603285340313223476269554377950376260124179177845609613467246895451399400399600318918594002145575389704647303490069486765521 [4563470917042538,4918267357693902,5357295601490836,5914591968771963,6645385058815171,7645630371691925,9098036821819648,11398740429777179,15597489641156326,25692170379932995]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5129 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab240 FermatRank62Midwindow.lab1218) : False:=by
  exact _c.finish FermatRank62Midwindow.lab240 FermatRank62Midwindow.lab1218 h 828652498124287 40 6413472016678372436898613976202078604207052977244046688832934252032436869926178529184638004012144255235486375437402112 3206736008339225016257682648863463116498974948451416652401527403116912160403425253611576929548677248573705130190439889 [3306100156266480,3580587091695878,3923475680359151,4363973516829186,4950676749140681,5770859331941879,6998511161743085,9037635167126382,13089973311568707,25043609890301142,965802894182333686]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5127 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab240 FermatRank62Midwindow.lab1283) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n5128 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5129 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5132 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab62 lab397) : False:=by
  exact _c.finish lab62 lab397 h 1219767446077951 39 860801642670149255218355334234889059134081892181331648101079406881173058984923209909543805400964886345959086286163117695041536 430400821335079464979202735247286585141222861784352729478285328074042409603247230581100626207332484552392903221538727457720017 [3469991326915639,3647045546502874,3854341571437325,4100351099897819,4397035990600497,4761851975003668,5221311833129926,5817735080428473,6623091094180025,7770479656354428]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5133 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab340 lab473) : False:=by
  exact _c.finish FermatRank62Midwindow.lab340 lab473 h 980756872896511 40 6725012833360541056393401048710070774485014782666653500789682866259164523319712577418310979695038174577805361610649356992512 3362506416680312978421694678756251920711667697147187113107930720104736583678372022390702422658758613158829577388449206300431 [3168422704137230,3360632745043417,3589871619165664,3867980164419863,4212450062904036,4650251474610474,5225259400599798,6013959708944021,7162662203117992,8990740320404967,12353959562711954]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5131 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab340 FermatRank62Midwindow.lab1977) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n5132 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5133 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5134 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab161 FermatRank62Midwindow.lab1978) : False:=by
  exact _c.finish FermatRank60Midwindow.lab161 FermatRank62Midwindow.lab1978 h 721835618979967 41 12526312532574946165817605422269684773841900346179778689126824711000853261574567439813746101586219248506809327026176 6263156266287574403857852419140178077584258237137367649719600830869993380570239918385481607740989565620775539896079 [2534415728694070,2704175083920436,2909018289418534,3161074802529331,3478793686603381,3891675732040747,4450006629674950,5247075640436661,6477646459003845,8627462546978370,13340626354462199,31970262952770351]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5130 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab161 FermatRank62Midwindow.lab1982) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n5131 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5134 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5126 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab161 FermatRank62Midwindow.lab1987) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:245191092879871∈X
  · exact n5127 _c _card _cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5130 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5118 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab161 FermatRank62Midwindow.lab1994) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:207163124531071∈X
  · exact n5119 _c _card _cover (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5126 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5106 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab161 FermatRank60Midwindow.lab1531) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:180458904744991∈X
  · exact n5107 _c _card _cover (admitChoice h (req 180458904744991 hp) (FermatRank60Midwindow.kill180458904744991 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5118 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5137 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab183 FermatRank62Midwindow.lab812) : False:=by
  exact _c.finish FermatRank62Midwindow.lab183 FermatRank62Midwindow.lab812 h 1219767446077951 40 4155178311396046513385332824660284980461184353917680455664364470386531339015813218743144916492533639848088567808 2077589155698048951036812465571115364758672724841930430186125668694253193386314715367950043310080939598234221281 [3234313581056592,3377337967859223,3542222613822834,3734393995547935,3961236663978114,4233063997827946,4564730047489258,4978437503237099,5508923506355382,6213758552027264,7195796693952487]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5139 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab362 FermatRank62Midwindow.lab919) : False:=by
  exact _c.finish FermatRank62Midwindow.lab362 FermatRank62Midwindow.lab919 h 1219767446077951 40 17428081012201683475278155007803931934688267380374342805914866555600109941359381446627247695824299815749397272311365632 8714040506100960612645690930566932244619042919343709046733443805598082506380249663212926573474108480855449519881655521 [2932169092343664,3041659111270053,3166106990679867,3308802631599453,3474077059712986,3667749651665832,3897827561468509,4175640483714929,4517763465348188,4949449819188958,5511166162698984]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5140 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab81 FermatRank62Midwindow.lab1188) : False:=by
  exact _c.finish FermatRank62Midwindow.lab81 FermatRank62Midwindow.lab1188 h 828652498124287 41 32462330557781613385822912692658476409853002764981878559877847424894776086061040771430819660097919061313191936 16231165278891085779658785695443334836830110279284464223508278178197523082472363784806496950446920490862449889 [2384483615946145,2501920217460142,2638532858953155,2799435940226443,2991740062477346,3225631258608627,3516235283489578,3887025134614611,4376500701381652,5052504824147026,6046758518398537,7653187607330986]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5138 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab81 FermatRank62Midwindow.lab1233) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n5139 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5140 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5136 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab81 FermatRank62Midwindow.lab1256) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:207163124531071∈X
  · exact n5137 _c _card _cover (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5138 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5143 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab254 FermatRank62Midwindow.lab871) : False:=by
  exact _c.finish FermatRank62Midwindow.lab254 FermatRank62Midwindow.lab871 h 1219767446077951 40 66482852982336744214165325194564559687378949662682887290629831526184501424253011499890318663880538237569417084928 33241426491168831848007059939363185443836844297757394769756101189065905074020331266013773614469206329303724543361 [2892187728098718,2997571397498064,3117129231925364,3253927059410953,3411983581323288,3596671757149809,3815341748402705,4078322558583318,4400601233356429,4804782292797342,5326631886854036]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5144 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab142 FermatRank62Midwindow.lab1725) : False:=by
  exact _c.finish FermatRank62Midwindow.lab142 FermatRank62Midwindow.lab1725 h 721835618979967 41 129849322231126453543291650770633905639412011059927514239511389699579104344244163085723278640391676245252767744 64924661115564389495225454887245059675704611212747037844488972638601466858890145233590117692206054388661944671 [2289375697176752,2420801146353683,2576281289135605,2763085440606966,2991740062477345,3278083170017009,3647098160446429,4140628545913493,4834487113724444,5881704440811850,7644425067055267,11236435337017488]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatRank68Midwindow
#print axioms FermatRank68Midwindow.n5144
