import BinaryChildSieveClash01
import BinaryChildSieveSets10
import BinaryChildSieveSets17
import BinaryRank56Clash11
import BinaryRank56Clash12
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank60Clash01
import FermatRank62Clash00
import FermatRank62Sets00
import FermatRank62Sets06
import FermatRank62Sets09
import FermatRank62Sets13
import FermatRank64NineGate
import FermatRank64Sets00
import FermatRank64Sets01
import FermatRank64Sets05
import FermatRank64Sets06
import FermatRank68Sets00
import FermatRank68Sets01
import FermatRank68Sets02
import FermatRank70Links0426
import FermatRank70Tree266

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank70Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8584 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1056 FermatRank62Midwindow.lab1056) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8585 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab502 FermatRank62Midwindow.lab502) : False:=by
  exact _c.completeState row8585 (by simpa only [same8585] using h) (close8585)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8583 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab502 FermatRank62Midwindow.lab1056) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n8584 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8585 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8587 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab724 FermatRank62Midwindow.lab724) : False:=by
  exact _c.completeState row8587 (by simpa only [same8587] using h) (close8587)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8588 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab34 FermatRank62Midwindow.lab34) : False:=by
  exact _c.completeState row8588 (by simpa only [same8588] using h) (close8588)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8586 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab34 FermatRank62Midwindow.lab724) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n8587 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8588 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8582 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab34 FermatRank62Midwindow.lab1056) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:609883723038847∈X
  · exact n8583 _c _card _cover (admitChoice h (req 609883723038847 hp) (FermatRank60Midwindow.kill609883723038847 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8586 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8591 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab25 FermatRank64Midwindow.lab481) : False:=by
  exact _c.finish FermatRank68Midwindow.lab25 FermatRank64Midwindow.lab481 h 1219767446077951 40 320914691551638488956011416207406122028128302668624314122596203191316213077619325740425457017290752 160457345775820670972747931137902054945115424002119289568328164043179403631406972905295910664244421 [4499346293439978,4832503002698934,5241000846202636,5753654812371055,6416121028183690,7305305789995203,8561622453817370,10471597890978842,13724757072610564,20506379207642148,43359098944092610]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8592 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab54 FermatRank68Midwindow.lab192) : False:=by
  exact _c.finish FermatRank64Midwindow.lab54 FermatRank68Midwindow.lab192 h 1219767446077951 41 2507146027747175694968839189120360328344752364598627454082782837432157914668900982347073882947584 1253573013873601047404122676193921102961791821065433432576346753458346468871023280804712461330363 [3893697440963879,4119460755788268,4386862636103809,4708592669296196,5103079771302324,5598150628252618,6237895444067093,7096582767423401,8309810028704373,10154276742766251,13295858414089517,19844883104165294]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8590 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab54 FermatRank64Midwindow.lab481) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:609883723038847∈X
  · exact n8591 _c _card _cover (admitChoice h (req 609883723038847 hp) (FermatRank60Midwindow.kill609883723038847 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8592 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8595 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab33 FermatRank64Midwindow.lab489) : False:=by
  exact _c.finish FermatRank68Midwindow.lab33 FermatRank64Midwindow.lab489 h 1219767446077951 40 41077707305116663380293203484345263709682508929675061864555834704197833313413940920020045266683953152 20538853652558526074683223480941692265192554244303109086247040977615493940500459590470925949843318721 [4226437762902090,4511587902156025,4856491852964746,5282130181602468,5820607582373877,6523652148984609,7480312716642207,8858023321398261,11013186631546352,14862550372637780,23697601528622608]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8596 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab106 FermatRank68Midwindow.lab214) : False:=by
  exact _c.finish FermatRank64Midwindow.lab106 FermatRank68Midwindow.lab214 h 1219767446077951 41 320919588321223932658540652221447372731894601013086420816842458626545572761046413437656603645968384 160459794160613748057456965659662574973814983216791530595518007192672114581219340651043365292483263 [3692399104373653,3889513182584642,4120776818829387,4395906161074926,4728689435781255,5139369906423769,5658924038418732,6337262087584641,7260303519093356,8589598372264186,10669024549309262,14383113263840635]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8594 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab106 FermatRank64Midwindow.lab489) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:609883723038847∈X
  · exact n8595 _c _card _cover (admitChoice h (req 609883723038847 hp) (FermatRank60Midwindow.kill609883723038847 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8596 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8598 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab14 FermatRank64Midwindow.lab456) : False:=by
  exact _c.finish FermatRank68Midwindow.lab14 FermatRank64Midwindow.lab456 h 1219767446077951 41 156696626734198480935552449320022520521547022787414215880173927339509869666806311396692117684224 78348313367100224435764141007506514000533700446112121057014459124949236624778815589480331502289 [3264619263532588,3407426875371872,3571678798483241,3762597316596704,3987250218258538,4255445029708189,4581199000421329,4985269311070817,5499757526395651,6177086106131237,7109100842116861,8472711047403877]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8599 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s431 FermatRank68Midwindow.lab147) : False:=by
  exact _c.finish FermatWindowSuccessorSieve.s431 FermatRank68Midwindow.lab147 h 1219767446077951 42 1224192396360925632309003510312675941574586115526673561563858807339920856771924307786657169408 612096198180471507032107285306008935791701193037044584279878535541248929729288987884679630767 [2958048828949259,3064568169755651,3184994403446340,3322241203487478,3480097290829715,3663581597738771,3879486698846001,4137238223327237,4450307600409090,4838643743097902,5333098207413658,5984052165314237,6879775008499644]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8597 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s431 FermatRank64Midwindow.lab456) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:609883723038847∈X
  · exact n8598 _c _card _cover (admitChoice h (req 609883723038847 hp) (FermatRank60Midwindow.kill609883723038847 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8599 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8593 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s431 FermatRank64Midwindow.lab489) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:323137607512171∈X
  · exact n8594 _c _card _cover (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8597 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8589 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s431 FermatRank62Midwindow.lab1082) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:272575268329471∈X
  · exact n8590 _c _card _cover (admitChoice h (req 272575268329471 hp) (FermatRank62Midwindow.kill272575268329471 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8593 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8581 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s431 FermatRank62Midwindow.lab1084) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:83420448834847∈X
  · exact n8582 _c _card _cover (admitChoice h (req 83420448834847 hp) (FermatWindowSuccessorSieve.kill83420448834847 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8589 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8579 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s431 FermatWindowSuccessorSieve.s696) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:70369817919487∈X
  · exact n8580 _c _card _cover (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8581 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8604 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1057 FermatRank62Midwindow.lab1057) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8605 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab504 FermatRank62Midwindow.lab504) : False:=by
  exact _c.completeState row8605 (by simpa only [same8605] using h) (close8605)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8603 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab504 FermatRank62Midwindow.lab1057) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n8604 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8605 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8607 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab727 FermatRank62Midwindow.lab727) : False:=by
  exact _c.completeState row8607 (by simpa only [same8607] using h) (close8607)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8608 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab36 FermatRank62Midwindow.lab36) : False:=by
  exact _c.completeState row8608 (by simpa only [same8608] using h) (close8608)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8606 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab36 FermatRank62Midwindow.lab727) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n8607 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8608 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8602 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab36 FermatRank62Midwindow.lab1057) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:609883723038847∈X
  · exact n8603 _c _card _cover (admitChoice h (req 609883723038847 hp) (FermatRank60Midwindow.kill609883723038847 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8606 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8611 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab26 FermatRank64Midwindow.lab482) : False:=by
  exact _c.finish FermatRank68Midwindow.lab26 FermatRank64Midwindow.lab482 h 1219767446077951 40 172292392060680041682617304547203276958576185933771830678753995723155789057785346056603755942233571441246208 86146196030340786724567994533808701950618001803172560748051309989422646449136999107822824557966372735270163 [4499181564789550,4832308104271716,5240765573490476,5753363599817533,6415748839132700,7304809511515997,8560920766179535,10470516423879840,13722841295761307,20501964835252412,43338710636715597]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8612 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab55 FermatRank68Midwindow.lab193) : False:=by
  exact _c.finish FermatRank64Midwindow.lab55 FermatRank68Midwindow.lab193 h 1219767446077951 41 1346034312974062825645447691775025601238876452607592427177765591587154602013948016067216843298699776884736 673017156487038499802851571165435368788854159238666103123648651495271262786318237393085053259712294791789 [3893577083420633,4119322668919240,4386702025669641,4708402768264548,5102850689977326,5597867286308651,6237533593600853,7096100668329315,8309128978938239,10153228047397521,13294002505266800,19840611130884906]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8610 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab55 FermatRank64Midwindow.lab482) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:609883723038847∈X
  · exact n8611 _c _card _cover (admitChoice h (req 609883723038847 hp) (FermatRank60Midwindow.kill609883723038847 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8612 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8615 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank68Midwindow.lab34 FermatRank64Midwindow.lab490) : False:=by
  exact _c.finish FermatRank68Midwindow.lab34 FermatRank64Midwindow.lab490 h 1219767446077951 40 22053762692345288851081426343964963207098061518635946224987305893961837788047027782249297564816721819423735808 11026881346172748790125776308815137690358832697821634715928188170698695076709668867626705796720183799910763063 [4226292411166826,4511418029264458,4856289835061766,5281884743215113,5820301274981842,6523256387622783,7479777073334092,8857249451510981,11011953033811555,14860231358432800,23691510059138413]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8616 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab108 FermatRank68Midwindow.lab215) : False:=by
  exact _c.finish FermatRank64Midwindow.lab108 FermatRank68Midwindow.lab215 h 1219767446077951 41 172295021033947569149073643312226275055453605614343329882713327296576857719117404548822637225130639214247936 86147510516974741175209940949226277474364268989090103857997645337755850325026112487444667172193538380060489 [3692290869583675,3889390081196304,4120635100887505,4395740643898527,4728492734138879,5139131101506344,5658626239565364,6336877633690296,7259783630000185,8588847952979551,10667829501503678,14380869056545494]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatRank70Midwindow
#print axioms FermatRank70Midwindow.n8616
