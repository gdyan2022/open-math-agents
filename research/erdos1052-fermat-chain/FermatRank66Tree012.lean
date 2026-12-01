import BinaryChildSieveSets30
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
import FermatRank58Clash00
import FermatRank58Sets00
import FermatRank58Sets01
import FermatRank58Sets02
import FermatRank60Clash01
import FermatRank60Clash02
import FermatRank60Sets00
import FermatRank60Sets02
import FermatRank60Sets04
import FermatRank60Sets06
import FermatRank60Sets09
import FermatRank60Sets11
import FermatRank60Sets17
import FermatRank64NineGate
import FermatRank64Sets01
import FermatRank64Sets06
import FermatRank64Sets08
import FermatRank64Sets10
import FermatRank66Sets00
import FermatRank66Sets01
import FermatRank66Sets02
import FermatRank66Sets03
import FermatRank66Tree003
import FermatRank66Tree004
import FermatRank66Tree008
import FermatRank66Tree010
import FermatRank66Tree011

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank66Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n422 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab484 FermatRank60Midwindow.lab771) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:609883723038847∈X
  · exact n423 _c _card _cover (admitChoice h (req 609883723038847 hp) (FermatRank60Midwindow.kill609883723038847 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n430 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n436 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab137 FermatRank60Midwindow.lab904) : False:=by
  exact _c.finish lab137 FermatRank60Midwindow.lab904 h 1219767446077951 37 400835884772183857996806732784895768235227260857097749934536196291024328535294982308318617947628711559036150476701696 200417942386093349884207879928673266108655424553351563950908620430270996318806031395939424886520415805817236769525777 [5218902071320404,5741823346933207,6422069063243906,7343208635487737,8660735031052099,10700652845304046,14281480247710385,22208815732829010]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n437 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab83 lab235) : False:=by
  exact _c.finish lab83 lab235 h 1219767446077951 38 3131530349782686390600052599881998189337712975446076171363564033523627566681992049283739202715849309054969925599232 1565765174891355892396016558194158989865632745761476855925094575785674001636852917677711011705336949128072609548247 [4686038184756712,5075886460294054,5564538901878373,6195007871416943,7039509555319103,8229316589549720,10030640094646375,13077979650240423,19347744831674265]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n435 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab83 FermatRank60Midwindow.lab904) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980794302729343∈X
  · exact n436 _c _card _cover (admitChoice h (req 980794302729343 hp) (FermatRank60Midwindow.kill980794302729343 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n437 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n438 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab156 lab306) : False:=by
  exact _c.finish FermatRank64Midwindow.lab156 lab306 h 980794302729343 39 253608087730353633116275253652763170756133747587938444278155208226591472848364326639494936691794475783028736 126804043865177997862145311876821075788206535324520701374041870940831903110890599936259412437432983229589727 [4186354806696323,4580300561623279,5084640713846634,5753339727842541,6682381789530559,8060555318410191,10317368873061327,14686254956642604,26739667017332746,214677424006816970]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n434 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab156 FermatRank60Midwindow.lab904) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828648012613111∈X
  · exact n435 _c _card _cover (admitChoice h (req 828648012613111 hp) (FermatRank60Midwindow.kill828648012613111 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n438 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n440 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab77 FermatRank64Midwindow.lab671) : False:=by
  exact _c.finish lab77 FermatRank64Midwindow.lab671 h 980794302729343 39 24465080857677237426562910936578110854200882620672470088777844011903340364703062885029212521217572726991952543744 12232540428838737966512101342702480907165668521819826862214539880458712387732099024996827079321045789739444054441 [4000470881509112,4353170135025524,4799156093496393,5381079834511035,6172267732695244,7310344717173961,9087500183128231,12252180934523075,19469938712771251,52391099159419031]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n441 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab75 lab298) : False:=by
  exact _c.finish FermatRank60Midwindow.lab75 lab298 h 980794302729343 40 1981313185393387758720900419162212271532294903030769095923087564270245881627846301871054192904644342054912 990656592696704732634839178644129171737144549740383215681745804817631614358390397761984554623095469726881 [3651088352483110,3925098811906264,4261774418456626,4685387598012012,5234604614877449,5975012351960809,7027484309081809,8641990042423559,11432723388351798,17421589469292826,39483057213183591]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n439 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab75 FermatRank64Midwindow.lab671) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828648012613111∈X
  · exact n440 _c _card _cover (admitChoice h (req 828648012613111 hp) (FermatRank60Midwindow.kill828648012613111 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n441 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n433 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab75 FermatRank60Midwindow.lab904) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:609883723038847∈X
  · exact n434 _c _card _cover (admitChoice h (req 609883723038847 hp) (FermatRank60Midwindow.kill609883723038847 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n439 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n421 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab75 FermatRank60Midwindow.lab905) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:360917808476671∈X
  · exact n422 _c _card _cover (admitChoice h (req 360917808476671 hp) (FermatRank58Midwindow.kill360917808476671 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n433 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n405 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab75 FermatRank60Midwindow.lab906) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:237438626791711∈X
  · exact n406 _c _card _cover (admitChoice h (req 237438626791711 hp) (FermatRank56Midwindow.kill237438626791711 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n421 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n389 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab75 FermatRank60Midwindow.lab907) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:180458891050561∈X
  · exact n390 _c _card _cover (admitChoice h (req 180458891050561 hp) (FermatRank56Midwindow.kill180458891050561 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n405 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n444 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab30 FermatRank60Midwindow.lab762) : False:=by
  exact _c.finish lab30 FermatRank60Midwindow.lab762 h 828648012613111 39 15116219981333829946295932153032015011080130790945198790917110933458296826384325423210557502019076096 7558109990667016469205923332031400303308544543814794237684367255219627671125012181854289430314209473 [2904214169186282,3109153369145164,3358997380863847,3670320900577422,4069000170554784,4597802711538197,5332857887990032,6424068891517843,8213048337948804,11683623320015001]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n445 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab228 lab232) : False:=by
  exact _c.finish FermatRank60Midwindow.lab228 lab232 h 828648012613111 40 118095468604170546455436969945562617274063521804259365554039929167642943956127542368832480484524032 59047734302086162983690959965536878083263765400787660563629926642962491041202398512932143697590719 [2654558603875884,2813521220427344,3002801655944045,3231987668963768,3515186126967446,3874041212631764,4343544501612340,4984199001224231,5910451017947376,7368052287838064,9998105654536176]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n443 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab228 FermatRank60Midwindow.lab762) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:609883723038847∈X
  · exact n444 _c _card _cover (admitChoice h (req 609883723038847 hp) (FermatRank60Midwindow.kill609883723038847 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n445 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n447 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab357 FermatRank60Midwindow.lab766) : False:=by
  exact _c.finish FermatRank60Midwindow.lab357 FermatRank60Midwindow.lab766 h 609883723038847 40 1889527497666728743286991519129001876385016348868149848864638866682287103298040677901319687752384512 944763748833379864098750241453978563994408881717978901854334400848560286002851913516859739985359929 [2439287339068000,2642531489293224,2896580232142275,3223203808209904,3658683497379380,4268319713379126,5182696720202514,6706452253966855,9753190515704391,18887227555546999,18028637729565729152]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n449 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab111 FermatRank64Midwindow.lab558) : False:=by
  exact _c.finish FermatRank64Midwindow.lab111 FermatRank64Midwindow.lab558 h 609883723038847 40 30232439962667659892591864306064030022160261581890397581834221866916593652768650846421115004038152192 15116219981334099606552298108261969138078421315624057869027311024763166532056595008330324052084320809 [2242261456700525,2407485273957271,2609922514405203,2863741090369709,3191346315848893,3630385741897580,4249366853245112,5187427107319817,6776964068762016,10057680629068988,20796293663448084]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n450 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set340 FermatRank64Midwindow.lab868) : False:=by
  exact _c.finish FermatRank56Midwindow.set340 FermatRank64Midwindow.lab868 h 609883723038847 41 59047734302085273227718484972781308637031760902129682777019964583821471978063771184416240242262016 29523867151043245096237478441186472938470518135546667310199105396465798138238794714952770280421599 [1989340359702871,2108571399186717,2250363543298508,2421789526799026,2633223394399900,2900521134848106,3249192879858467,3723069707375737,4404350150899963,5467342001334728,7357690389098424,11656724102958952]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n448 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set340 FermatRank60Midwindow.lab1360) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:360917808476671∈X
  · exact n449 _c _card _cover (admitChoice h (req 360917808476671 hp) (FermatRank58Midwindow.kill360917808476671 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n450 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n446 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set340 FermatRank60Midwindow.lab1362) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:237438626791711∈X
  · exact n447 _c _card _cover (admitChoice h (req 237438626791711 hp) (FermatRank56Midwindow.kill237438626791711 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n448 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n442 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set340 FermatRank60Midwindow.lab1364) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:180458891050561∈X
  · exact n443 _c _card _cover (admitChoice h (req 180458891050561 hp) (FermatRank56Midwindow.kill180458891050561 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n446 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n388 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set340 FermatRank58Midwindow.lab102) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:103581759832063∈X
  · exact n389 _c _card _cover (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n442 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n316 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set340 FermatWindowSuccessorSieve.s1213) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:70369817919487∈X
  · exact n317 _c _card _cover (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n388 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n180 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set340 FermatWindowSuccessorSieve.s1214) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:70369549481983∈X
  · exact n181 _c _card _cover (admitChoice h (req 70369549481983 hp) (FermatRank56Midwindow.kill70369549481983 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n316 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n158 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set340 FermatRank56Midwindow.set800) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:61299643920583∈X
  · exact n159 _c _card _cover (admitChoice h (req 61299643920583 hp) (FermatRank56Midwindow.kill61299643920583 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n180 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n156 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set340 FermatRank56Midwindow.set801) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:30649354287367∈X
  · exact n157 _c _card _cover (admitChoice h (req 30649354287367 hp) (FermatRank56Midwindow.kill30649354287367 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n158 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n154 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set340 FermatRank56Midwindow.set802) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:22557363029791∈X
  · exact n155 _c _card _cover (admitChoice h (req 22557363029791 hp) (FermatRank56Midwindow.kill22557363029791 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n156 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n152 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set340 FermatRank56Midwindow.set803) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:7674622441183∈X
  · exact n153 _c _card _cover (admitChoice h (req 7674622441183 hp) (FermatRank56Midwindow.kill7674622441183 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n154 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n150 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set340 FermatRank56Midwindow.set804) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:5639340757447∈X
  · exact n151 _c _card _cover (admitChoice h (req 5639340757447 hp) (FermatRank56Midwindow.kill5639340757447 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n152 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n453 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab0 FermatRank56Midwindow.set434) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n459 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab19 FermatRank58Midwindow.lab43) : False:=by
  exact _c.finish lab19 FermatRank58Midwindow.lab43 h 828648012613111 36 122733293498080706500642429253957107356829531483121097773273577445016559160812454878716892916166339222734081359872 61366646749040829880350712671763734129621963050791188434934363627252111077631184076306692069093776968315111992081 [4635040065125674,5335253501113787,6351159571987710,7958388481847396,10885156745530647,17888074957571916]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatRank66Midwindow
#print axioms FermatRank66Midwindow.n459
