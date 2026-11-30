import BinaryChildSieveClash00
import BinaryChildSieveClash01
import BinaryChildSieveSets05
import BinaryChildSieveSets06
import BinaryChildSieveSets07
import BinaryChildSieveSets08
import BinaryChildSieveSets18
import BinaryChildSieveSets19
import BinaryRank56Clash08
import BinaryRank56Clash09
import BinaryRank56Clash10
import BinaryRank56Clash11
import FermatOrdinaryCountContext
import FermatRank62Sets00
import FermatRank62Sets14
import FermatRank62Tree137

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank62Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4450 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s295 lab1126) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369817919487∈X
  · exact n4451 c (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4452 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4448 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s295 FermatWindowSuccessorSieve.s762) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369549481983∈X
  · exact n4449 c (admitChoice h (req 70369549481983 hp) (FermatRank56Midwindow.kill70369549481983 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4450 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4446 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s295 FermatWindowSuccessorSieve.s763) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70368206127103∈X
  · exact n4447 c (admitChoice h (req 70368206127103 hp) (FermatRank56Midwindow.kill70368206127103 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4448 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4444 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s295 FermatWindowSuccessorSieve.s768) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:10427556104353∈X
  · exact n4445 c (admitChoice h (req 10427556104353 hp) (FermatWindowSuccessorSieve.kill10427556104353 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4446 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4454 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s335 FermatWindowSuccessorSieve.s765) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s335 FermatWindowSuccessorSieve.s765 h 70368206127103 33 2127451295434775814853290406226065909996126389205852393300154608837904045576096367996490197244177223602221346717696 1063725647717472241794928698028275774227684458419900621828355012517731773565359058871421151842085233590637188574787 [416235362748861,491769742931667,609514636132967]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4455 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s253 FermatWindowSuccessorSieve.s770) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s253 FermatWindowSuccessorSieve.s770 h 36333586956817 34 43073098015170010420654326136800819239644046483442957669688498930788947264446336514150938985558392860311552 21536549007589518875516566135596303925592184135990390751871131089880581551133277465780761665020760135438587 [162227953455024,181260027745321,207071291295132,244068725095992]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4453 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s253 FermatWindowSuccessorSieve.s773) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:7674622441183∈X
  · exact n4454 c (admitChoice h (req 7674622441183 hp) (FermatRank56Midwindow.kill7674622441183 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4455 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4443 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s253 FermatWindowSuccessorSieve.s776) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:5213778052177∈X
  · exact n4444 c (admitChoice h (req 5213778052177 hp) (FermatWindowSuccessorSieve.kill5213778052177 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4453 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4457 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s280 FermatWindowSuccessorSieve.s727) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4458 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s208 FermatWindowSuccessorSieve.s731) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4456 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s208 FermatWindowSuccessorSieve.s735) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:5213778052177∈X
  · exact n4457 c (admitChoice h (req 5213778052177 hp) (FermatWindowSuccessorSieve.kill5213778052177 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4458 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4442 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s208 FermatWindowSuccessorSieve.s776) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4764716586241∈X
  · exact n4443 c (admitChoice h (req 4764716586241 hp) (FermatRank56Midwindow.kill4764716586241 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4456 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4422 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s208 FermatWindowSuccessorSieve.s778) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4398180729727∈X
  · exact n4423 c (admitChoice h (req 4398180729727 hp) (FermatRank56Midwindow.kill4398180729727 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4442 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4463 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s350 FermatWindowSuccessorSieve.s769) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4465 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab9 FermatWindowSuccessorSieve.s764) : False:=by
  exact c.finish lab9 FermatWindowSuccessorSieve.s764 h 279747890743306 32 328616644148877812690955690196383868956803381932671297661538512067907802191482189558195667985705730048 164308322074439493689752855939986490095166734241008970759314792228294559968620531332679669468506552909 [8951932503785805,4234678641757965532876807512224]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4467 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab15 lab1128) : False:=by
  exact c.finish lab15 lab1128 h 279726661711388 32 5134635064826215823296182659318497952450052842697989025961539251061059409241909211846807312276652032 2567317532413117089598869085627331983109895202289681647811596424465997800344501825525463306976445621 [8951253174764426,3613512449005199845289331536868]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4469 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab20 lab1127) : False:=by
  exact c.finish lab20 lab1127 h 609883723038847 32 176427409470136362683000119856336155605582014396182354615044091620511527995172194361962246084847177155836116992 88213704735068496703081410769458333710170814412719432927522892411353634098635011274786971395742898465222058827 [8951117442494589,16018057333746394]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4470 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s298 lab1123) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s298 lab1123 h 609883723038847 33 2507146027747175694968839189120360328344752364598627454082782837432157914668900982347073882947584 1253573013873610143045806715266840249273487156133837156283771024890655403224950073831900157680821 [1855432511411253,1981920707141088,2137003000034524]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4468 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s298 lab1127) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369817919487∈X
  · exact n4469 c (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4470 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4466 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s298 lab1128) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369549481983∈X
  · exact n4467 c (admitChoice h (req 70369549481983 hp) (FermatRank56Midwindow.kill70369549481983 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4468 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4464 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s298 FermatWindowSuccessorSieve.s764) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70368206127103∈X
  · exact n4465 c (admitChoice h (req 70368206127103 hp) (FermatRank56Midwindow.kill70368206127103 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4466 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4462 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s298 FermatWindowSuccessorSieve.s769) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:10427556104353∈X
  · exact n4463 c (admitChoice h (req 10427556104353 hp) (FermatWindowSuccessorSieve.kill10427556104353 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4464 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4472 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s337 FermatWindowSuccessorSieve.s766) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s337 FermatWindowSuccessorSieve.s766 h 70368206127103 33 61916037043543367460028138098819133485384215719711534247596486383445183800870196933470443528270135689216 30958018521774138253122576530315202275569947130861767115215229041735544628241981669099508569547758384997 [416217149342610,491743525107533,609473062006811]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4473 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s262 FermatWindowSuccessorSieve.s771) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s262 FermatWindowSuccessorSieve.s771 h 36333586956817 34 1253573013873587847484419594560180164172376182299313727041391418716078957334450491173536941473792 626786506936925288858713249259218190453578844163715001857187529214133077784319564086704296002797 [162225268039825,181256573699948,207066642651811,244062058611417]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4471 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s262 FermatWindowSuccessorSieve.s774) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:7674622441183∈X
  · exact n4472 c (admitChoice h (req 7674622441183 hp) (FermatRank56Midwindow.kill7674622441183 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4473 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4461 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s262 FermatWindowSuccessorSieve.s777) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:5213778052177∈X
  · exact n4462 c (admitChoice h (req 5213778052177 hp) (FermatWindowSuccessorSieve.kill5213778052177 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4471 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4475 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s282 FermatWindowSuccessorSieve.s728) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4476 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s220 FermatWindowSuccessorSieve.s732) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4474 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s220 FermatWindowSuccessorSieve.s736) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:5213778052177∈X
  · exact n4475 c (admitChoice h (req 5213778052177 hp) (FermatWindowSuccessorSieve.kill5213778052177 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4476 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4460 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s220 FermatWindowSuccessorSieve.s777) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4764716586241∈X
  · exact n4461 c (admitChoice h (req 4764716586241 hp) (FermatRank56Midwindow.kill4764716586241 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4474 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4479 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s289 FermatWindowSuccessorSieve.s767) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4480 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s239 FermatWindowSuccessorSieve.s772) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)

end FermatRank62Midwindow
#print axioms FermatRank62Midwindow.n4480
