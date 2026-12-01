import BinaryChildSieveSets09
import BinaryRank56Clash11
import BinaryRank56Clash12
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank60Clash00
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
import FermatRank64Sets00
import FermatRank64Sets01
import FermatRank64Sets05
import FermatRank64Sets07
import FermatRank64Sets11
import FermatRank66Tree137

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank66Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4473 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab116 FermatRank62Midwindow.lab1200) : False:=by
  exact _c.finish FermatRank62Midwindow.lab116 FermatRank62Midwindow.lab1200 h 828652498124287 38 400842001042398277306163373512629912762940811077752918052058390752027304370386158074039875250759015952217898464837632 200421000521201270304937857866984225209672401551187062307499992513776754636149802543691567930760670619857404137201969 [3572815137592665,3924025659009645,4378329618380103,4988927920497272,5853231760722121,7170829028762604,9425071019273640,14165461895928514,30561010740943256]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4471 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab116 FermatRank62Midwindow.lab1248) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n4472 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4473 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4469 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab116 FermatRank62Midwindow.lab1267) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:207163124531071∈X
  · exact n4470 _c _card _cover (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4471 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4476 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab268 FermatRank62Midwindow.lab882) : False:=by
  exact _c.finish FermatRank62Midwindow.lab268 FermatRank62Midwindow.lab882 h 1219767446077951 37 820924418134831671923022588953866061338502781087237976170615584260151919350550851735633664513554464670142256055987470336 410462209067418820733144585204114665380558793857755109007737181602717659524023019872113534771672420799017493222040931281 [5088195547727928,5579747638084861,6214404454067627,7065305194894984,8265664503574863,10086392863090129,13175999588359859,19570310773207106]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4477 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab170 FermatRank62Midwindow.lab1728) : False:=by
  exact _c.finish FermatRank62Midwindow.lab170 FermatRank62Midwindow.lab1728 h 721835618979967 38 1603368004169593109224653494050519651051763244311011672208233563008109217481544632296159501003036063808871593859350528 801684002084805653873807465395080597146228583907491712750990855183373606989023293323250959773952882969121423096555791 [3347963144457031,3713059677164089,4196063021959041,4865088457902329,5853231760722118,7460324850061053,10533096775412577,18757344669994301,112221275253362289]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4475 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab170 FermatRank62Midwindow.lab1733) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:245191092879871∈X
  · exact n4476 _c _card _cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4477 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4480 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab440 FermatRank62Midwindow.lab986) : False:=by
  exact _c.finish FermatRank62Midwindow.lab440 FermatRank62Midwindow.lab986 h 1219767446077951 37 3443206570680597020873421336939556236536327568725326592404317627524692235939692839638175221603859545383836345144652470780166144 1721603285340313223476269554377950376260124179177845609613467246895451399400399600318918594002145575389704647303490069486765521 [4329446767450613,4659411180973170,5067712055464305,5586003526062410,6265648769740018,7195887408651224,8546640650800275,10686319152916106]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4481 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab240 FermatRank62Midwindow.lab1218) : False:=by
  exact _c.finish FermatRank62Midwindow.lab240 FermatRank62Midwindow.lab1218 h 828652498124287 38 6413472016678372436898613976202078604207052977244046688832934252032436869926178529184638004012144255235486375437402112 3206736008339225016257682648863463116498974948451416652401527403116912160403425253611576929548677248573705130190439889 [3140795148453156,3396967240839679,3716976960340248,4128083056460041,4675639151966199,5441095941545200,6586834034581727,8489899702452056,12271849979595662]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4479 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab240 FermatRank62Midwindow.lab1283) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n4480 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4481 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4483 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab340 FermatRank62Midwindow.lab1977) : False:=by
  exact _c.finish FermatRank62Midwindow.lab340 FermatRank62Midwindow.lab1977 h 721835618979967 38 6725012833360541056393401048710070774485014782666653500789682866259164523319712577418310979695038174577805361610649356992512 3362506416680312978421694678756251920711667697147187113107930720104736583678372022390702422658758613158829577388449206300431 [3010001568930368,3292043053740478,3653389088727966,4132959795498480,4800124041885149,5791715862281843,7420399347261683,10590761544934213,19458755455098850]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4484 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab161 FermatRank62Midwindow.lab1978) : False:=by
  exact _c.finish FermatRank60Midwindow.lab161 FermatRank62Midwindow.lab1978 h 721835618979967 39 12526312532574946165817605422269684773841900346179778689126824711000853261574567439813746101586219248506809327026176 6263156266287574403857852419140178077584258237137367649719600830869993380570239918385481607740989565620775539896079 [2410785693148018,2568966329724414,2759837864320148,2994702444501472,3290750784624820,3675471524705150,4195720536550667,4938424132175681,6085061825124824,8088246137792221]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4482 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab161 FermatRank62Midwindow.lab1982) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n4483 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4484 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4478 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab161 FermatRank62Midwindow.lab1987) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:245191092879871∈X
  · exact n4479 _c _card _cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4482 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4474 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab161 FermatRank62Midwindow.lab1994) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:207163124531071∈X
  · exact n4475 _c _card _cover (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4478 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4468 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab161 FermatRank60Midwindow.lab1531) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:180458904744991∈X
  · exact n4469 _c _card _cover (admitChoice h (req 180458904744991 hp) (FermatRank60Midwindow.kill180458904744991 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4474 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4487 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab183 FermatRank62Midwindow.lab812) : False:=by
  exact _c.finish FermatRank62Midwindow.lab183 FermatRank62Midwindow.lab812 h 1219767446077951 38 4155178311396046513385332824660284980461184353917680455664364470386531339015813218743144916492533639848088567808 2077589155698048951036812465571115364758672724841930430186125668694253193386314715367950043310080939598234221281 [3072597902003763,3204141148994647,3355789844674263,3532534860653452,3741167960423774,3991174626523491,4296216515284007,4676714018192427,5164615787208170]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4489 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab362 FermatRank62Midwindow.lab919) : False:=by
  exact _c.finish FermatRank62Midwindow.lab362 FermatRank62Midwindow.lab919 h 1219767446077951 38 17428081012201683475278155007803931934688267380374342805914866555600109941359381446627247695824299815749397272311365632 8714040506100960612645690930566932244619042919343709046733443805598082506380249663212926573474108480855449519881655521 [2785560637726481,2885676592743383,2999469780644084,3129948435296780,3281072778617820,3458163957284928,3668543587264479,3922571363489782,4235403248763926]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4490 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab81 FermatRank62Midwindow.lab1188) : False:=by
  exact _c.finish FermatRank62Midwindow.lab81 FermatRank62Midwindow.lab1188 h 828652498124287 39 32462330557781613385822912692658476409853002764981878559877847424894776086061040771430819660097919061313191936 16231165278891085779658785695443334836830110279284464223508278178197523082472363784806496950446920490862449889 [2268167341997552,2376824206587135,2503223481570941,2652097206530315,2830024383424516,3046429522019259,3315307553004459,3658376597284340,4111258234631249,4736723272637837]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4488 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab81 FermatRank62Midwindow.lab1233) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n4489 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4490 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4486 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab81 FermatRank62Midwindow.lab1256) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:207163124531071∈X
  · exact n4487 _c _card _cover (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4488 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4493 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab254 FermatRank62Midwindow.lab871) : False:=by
  exact _c.finish FermatRank62Midwindow.lab254 FermatRank62Midwindow.lab871 h 1219767446077951 38 66482852982336744214165325194564559687378949662682887290629831526184501424253011499890318663880538237569417084928 33241426491168831848007059939363185443836844297757394769756101189065905074020331266013773614469206329303724543361 [2747578341693782,2843849787369958,2953069798666134,3078039110253604,3222428937916439,3391147656741249,3590909880849604,3831151494426753,4125563656271652]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4494 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab142 FermatRank62Midwindow.lab1725) : False:=by
  exact _c.finish FermatRank62Midwindow.lab142 FermatRank62Midwindow.lab1725 h 721835618979967 39 129849322231126453543291650770633905639412011059927514239511389699579104344244163085723278640391676245252767744 64924661115564389495225454887245059675704611212747037844488972638601466858890145233590117692206054388661944671 [2177698833899837,2299761089035999,2444164299949164,2617659891101336,2830024383424516,3095967438349397,3438692551278062,3897062160859758,4541487894710841,5514097913261109]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4492 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab142 FermatRank62Midwindow.lab1729) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:245191092879871∈X
  · exact n4493 _c _card _cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4494 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4497 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab95 FermatRank64Midwindow.lab415) : False:=by
  exact _c.finish FermatRank64Midwindow.lab95 FermatRank64Midwindow.lab415 h 1219767446077951 38 278849296195226935604450480124862910955012278085989484894637864889601759061750103146035963133188797051990356356981850112 139424648097615573777282351675724963074670009827262048373557253209097901793085482936656752415548126823164157006514300801 [2515764187148489,2590142937651332,2673578854255328,2767833541709097,2875157115472044,2998470152043815,3141633507669847,3309859844984272,3510362025705344]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4498 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab212 FermatRank64Midwindow.lab585) : False:=by
  exact _c.finish FermatRank62Midwindow.lab212 FermatRank64Midwindow.lab585 h 828652498124287 39 519397288924505814173166603082535622557648044239710056958045558798316417376976652342893114561566704981011070976 259698644462257752407494168708812802719485750705187886709672490239860841026136466930128755330367207447734593409 [2090315031830450,2177563538398608,2277775619519644,2394072380024762,2530664262086376,2693371732934378,2890476198825117,3134174363930033,3443202226586376,3847896011351478]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4496 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab212 FermatRank62Midwindow.lab1274) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n4497 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4498 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4500 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab58 FermatRank64Midwindow.lab907) : False:=by
  exact _c.finish FermatRank64Midwindow.lab58 FermatRank64Midwindow.lab907 h 721835618979967 39 544627531631302608602442343993872872959008355636698212684839579862503435667480670207101490494509369242168664759730176 272313765815656528152262864430193971084869549221809689946489044590566892834782016032259268602904114985167544589084511 [2033028273978087,2135089476886438,2254380384838185,2395666235876131,2565647955800704,2774056122912494,3035581390889481,3373496503902203,3826995027961048,4467614317059993]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4501 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s395 FermatRank64Midwindow.lab912) : False:=by
  exact _c.finish FermatWindowSuccessorSieve.s395 FermatRank64Midwindow.lab912 h 721835618979967 40 1014447829930675418306966021645577387807906336405683704996182732027961752689407524107213114378059970666037248 507223914965349241359064125950450940236756195988441346978057924776108173070756003036386749491758544919848799 [1759330117374831,1826649175663474,1903310576422409,1991404079584588,2093692931074662,2213908951098239,2357217675975609,2530980033037161,2746057318644008,3019172610252497,3377481996482818]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4499 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s395 FermatRank62Midwindow.lab1979) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n4500 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4501 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4495 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s395 FermatRank62Midwindow.lab1983) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:245191092879871∈X
  · exact n4496 _c _card _cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4499 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4491 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s395 FermatRank62Midwindow.lab1989) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:207163124531071∈X
  · exact n4492 _c _card _cover (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4495 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4485 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s395 FermatRank60Midwindow.lab1523) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:180458904744991∈X
  · exact n4486 _c _card _cover (admitChoice h (req 180458904744991 hp) (FermatRank60Midwindow.kill180458904744991 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4491 _c _card _cover (exclude h req hp (by decide +kernel))

end FermatRank66Midwindow
#print axioms FermatRank66Midwindow.n4485
