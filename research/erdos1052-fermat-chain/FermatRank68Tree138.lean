import BinaryChildSieveSets11
import BinaryRank56Clash12
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank60Clash02
import FermatRank60Sets00
import FermatRank60Sets01
import FermatRank60Sets02
import FermatRank60Sets03
import FermatRank60Sets05
import FermatRank60Sets12
import FermatRank62Sets07
import FermatRank62Sets09
import FermatRank62Sets11
import FermatRank62Sets18
import FermatRank64NineGate
import FermatRank64Sets04
import FermatRank64Sets07
import FermatRank64Sets08
import FermatRank68Extra0597
import FermatRank68Extra0600
import FermatRank68Extra0603
import FermatRank68Extra0606
import FermatRank68Extra0607

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank68Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4467 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab64 FermatRank60Midwindow.lab983) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4469 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab109 FermatRank60Midwindow.lab996) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4471 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab142 FermatRank60Midwindow.lab1028) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4473 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab166 FermatRank60Midwindow.lab1034) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4477 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab969 FermatRank60Midwindow.lab969) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4478 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab789 FermatRank62Midwindow.lab789) : False:=by
  exact _c.completeState row4478 (by simpa only [same4478] using h) (close4478)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4476 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab789 FermatRank60Midwindow.lab969) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959903∈X
  · exact n4477 _c _card _cover (admitChoice h (req 1443671237959903 hp) (FermatRank60Midwindow.kill1443671237959903 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4478 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4480 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1491 FermatRank62Midwindow.lab1491) : False:=by
  exact _c.completeState row4480 (by simpa only [same4480] using h) (close4480)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4481 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab300 FermatRank60Midwindow.lab300) : False:=by
  exact _c.completeState row4481 (by simpa only [same4481] using h) (close4481)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4479 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab300 FermatRank62Midwindow.lab1491) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959903∈X
  · exact n4480 _c _card _cover (admitChoice h (req 1443671237959903 hp) (FermatRank60Midwindow.kill1443671237959903 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4481 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4475 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab300 FermatRank60Midwindow.lab969) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n4476 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4479 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4485 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab976 FermatRank60Midwindow.lab976) : False:=by
  exact _c.completeState row4485 (by simpa only [same4485] using h) (close4485)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4486 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab890 FermatRank62Midwindow.lab890) : False:=by
  exact _c.completeState row4486 (by simpa only [same4486] using h) (close4486)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4484 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab890 FermatRank60Midwindow.lab976) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959903∈X
  · exact n4485 _c _card _cover (admitChoice h (req 1443671237959903 hp) (FermatRank60Midwindow.kill1443671237959903 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4486 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4488 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1496 FermatRank62Midwindow.lab1496) : False:=by
  exact _c.completeState row4488 (by simpa only [same4488] using h) (close4488)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4489 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab423 FermatRank60Midwindow.lab423) : False:=by
  exact _c.completeState row4489 (by simpa only [same4489] using h) (close4489)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4487 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab423 FermatRank62Midwindow.lab1496) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959903∈X
  · exact n4488 _c _card _cover (admitChoice h (req 1443671237959903 hp) (FermatRank60Midwindow.kill1443671237959903 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4489 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4483 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab423 FermatRank60Midwindow.lab976) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n4484 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4487 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4493 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab1006 FermatRank60Midwindow.lab1006) : False:=by
  exact _c.finish FermatRank60Midwindow.lab1006 FermatRank60Midwindow.lab1006 h 3000000000000001 38 107600205333768656902294416779361132391760236522666456012634925860146632373115401238692975675120610793244885785770389711880192 53800102666884487062341140515476302641154554837248613424123050700765755124924995679185089240158383249959686469432748407379211 [12889404906796607,14150089249653673,15779153817724415,17965690182308196,21054919633807858,25751250530817578,33749655371230178,50420892739504679,106575281599800904]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4494 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab564 FermatRank64Midwindow.lab564) : False:=by
  exact _c.finish FermatRank64Midwindow.lab564 FermatRank64Midwindow.lab564 h 3000000000000001 39 3362506416680270528196700524355035387242507391333326750394841433129582261659856288709155489847519087288902680805324678496256 1681253208340141385266078968533192124962147654683805093436468573521115571952734793250839621992564687334814824050454356768339 [10711824611138830,11489029717578541,12440447057888227,13632045216774298,15167911088560879,17222430756991998,20111695347797766,24474131646010558,31821972881396395,46813826699141261]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4492 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab564 FermatRank60Midwindow.lab1006) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959903∈X
  · exact n4493 _c _card _cover (admitChoice h (req 1443671237959903 hp) (FermatRank60Midwindow.kill1443671237959903 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4494 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4496 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab695 FermatRank64Midwindow.lab695) : False:=by
  exact _c.finish FermatRank64Midwindow.lab695 FermatRank64Midwindow.lab695 h 3000000000000001 39 88213704735068181341500059928168077802791007198091177307522045810255763997586097180981123042423588577918058496 44106852367534256864762627595663174517485044210989819073128619399304993514419282288127725427520992329515734261 [10350356282079141,11063708935379692,11930405487955641,13005845022839592,14375765832397722,16180309035138552,18665303690438452,22305046718261133,28148051561521237,39063200127905582]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4497 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab591 FermatRank62Midwindow.lab591) : False:=by
  exact _c.finish FermatRank62Midwindow.lab591 FermatRank62Midwindow.lab591 h 3000000000000001 40 2756678272970880666921876872755252431337218974940349290860063931570492624924565536905660095075737143059939328 1378339136485446481769691310348975256738516601176599187463600738086217486097900053312311644474578543832015789 [8967273387766379,9449204918048621,10015819593306885,10691587609854390,11511411997760934,12526851981053440,13817404613560447,15512392788484865,17837254622972929,21223214101996486,26611518547152058]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4495 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab591 FermatRank64Midwindow.lab695) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959903∈X
  · exact n4496 _c _card _cover (admitChoice h (req 1443671237959903 hp) (FermatRank60Midwindow.kill1443671237959903 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4497 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4491 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab591 FermatRank60Midwindow.lab1006) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n4492 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4495 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4500 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1504 FermatRank62Midwindow.lab1504) : False:=by
  exact _c.finish FermatRank62Midwindow.lab1504 FermatRank62Midwindow.lab1504 h 3000000000000001 39 210156651042516908012293782772189711702656711958332921899677589570598891353741018044322218115469942955556417550332792406016 105078325521258890599896722874708467242304987189900967950076472061515616463602746521991327532525341085775595448124029035147 [9386425474278585,9943471432704785,10606978189902154,11410689944928112,12404296536897543,13664113986322499,15313677664776849,17566945407515102,20829558805114292,25975458392973373]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4501 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab328 FermatRank64Midwindow.lab328) : False:=by
  exact _c.finish FermatRank64Midwindow.lab328 FermatRank64Midwindow.lab328 h 3000000000000001 40 6567395345078653375384180711630928490708022248697903809364924674081215354804406813885069316108435717361138048447899762688 3283697672539342605793488073088473669535710132857022711258818701736281128987308650747474794851095542114485254629402421203 [8251480727494899,8639248657627968,9088847527993054,9616347278964641,10243914854654832,11003008745077329,11939817190043424,13125022234394335,14672517737832907,16778389194684746,19811376479284848]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4499 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab328 FermatRank62Midwindow.lab1504) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959903∈X
  · exact n4500 _c _card _cover (admitChoice h (req 1443671237959903 hp) (FermatRank60Midwindow.kill1443671237959903 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4501 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4503 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab688 FermatRank64Midwindow.lab688) : False:=by
  exact _c.finish FermatRank64Midwindow.lab688 FermatRank64Midwindow.lab688 h 3000000000000001 40 172292392060680041682617304547203276958576185933771830678753995723155789057785346056603755942233571441246208 86146196030340449398364788384142966890569613363672419257830269482325968820113891551172476177249852096218997 [8040581275878491,8402580327751382,8820597766085237,9308727100939519,9886222271004299,10580097540660425,11429475365239763,12493226308688826,13864229059262566,15698072687985435,18276731137841910]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4504 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s448 FermatWindowSuccessorSieve.s448) : False:=by
  exact _c.finish FermatWindowSuccessorSieve.s448 FermatWindowSuccessorSieve.s448 h 3000000000000001 41 5384137251896251302581790767100102404955505810430369708711062366348618408055792064268867373194799107538944 2692068625948140908436905883070196660293969866277647375590485968061839188722634776848567158235974829879853 [7234302771168150,7498908168144046,7798788806282636,8141502408238584,8536931733148031,8998253153797673,9543433436750497,10197624381383502,10997153471834969,11996506646614830,13281294308104143,14994178309280896]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4502 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s448 FermatRank64Midwindow.lab688) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959903∈X
  · exact n4503 _c _card _cover (admitChoice h (req 1443671237959903 hp) (FermatRank60Midwindow.kill1443671237959903 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4504 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4498 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s448 FermatRank62Midwindow.lab1504) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n4499 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4502 _c _card _cover (exclude h req hp (by decide +kernel))

end FermatRank68Midwindow
#print axioms FermatRank68Midwindow.n4498
