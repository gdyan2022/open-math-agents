import BinaryChildSieveSets08
import BinaryChildSieveSets09
import BinaryChildSieveSets10
import BinaryChildSieveSets20
import BinaryChildSieveSets25
import BinaryChildSieveSets33
import BinaryRank56Clash09
import BinaryRank56Clash10
import BinaryRank56Clash11
import BinaryRank56Sets08
import BinaryRank56Sets20
import BinaryRank56Sets21
import FermatRank58Context
import FermatRank58Sets00
import FermatRank58Sets02
import FermatRank58Tree031

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank58Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n544 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set348 FermatRank56Midwindow.set818) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:51791489393023∈X
  · exact n545 c (admitChoice h (req 51791489393023 hp) (FermatRank56Midwindow.kill51791489393023 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n546 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n542 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set348 FermatRank56Midwindow.set837) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:45114726186247∈X
  · exact n543 c (admitChoice h (req 45114726186247 hp) (FermatRank56Midwindow.kill45114726186247 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n544 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n540 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set348 FermatRank56Midwindow.set838) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:30649354287367∈X
  · exact n541 c (admitChoice h (req 30649354287367 hp) (FermatRank56Midwindow.kill30649354287367 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n542 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n538 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set348 FermatRank56Midwindow.set839) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:30649237372927∈X
  · exact n539 c (admitChoice h (req 30649237372927 hp) (FermatRank56Midwindow.kill30649237372927 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n540 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n536 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set348 FermatRank56Midwindow.set840) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:7674622441183∈X
  · exact n537 c (admitChoice h (req 7674622441183 hp) (FermatRank56Midwindow.kill7674622441183 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n538 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n559 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s342 FermatWindowSuccessorSieve.s1328) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n561 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s374 FermatWindowSuccessorSieve.s819) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n563 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s387 FermatWindowSuccessorSieve.s1025) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n565 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s421 FermatWindowSuccessorSieve.s820) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s421 FermatWindowSuccessorSieve.s820 h 639045529249477 32 1663346293086501725161841268562055824081128409794103726385312541270047653134146927837679976448 831673146543252164011113753705152245187322665143118057837516158693553997330151853424147937369 [20449456935983281,28047818756709361529737063579653]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n567 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s437 FermatWindowSuccessorSieve.s1324) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s437 FermatWindowSuccessorSieve.s1324 h 272689183949382 32 27252265665929244265051607344120722621745207866066595453096960676168460748949863265692548734124032 13626132832964672101991536108266408580254258359921792358564778173118489578039179451776301717975631 [8726053886380246,7777567323556072537708218538608]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n569 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X lab5 FermatWindowSuccessorSieve.s1325) : False:=by
  exact c.finish lab5 FermatWindowSuccessorSieve.s1325 h 272664982383264 32 14631171972694055988418045464671353228995098115427585771189170272944557359955371531007529503852844525027328 7315585986347054824152209437853798252635632455722613982472867996029947011974873798555495805307336706132793 [8725279436264472,10154937568392039503601432177593]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n571 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X lab14 lab94) : False:=by
  exact c.finish lab14 lab94 h 166840907614207 32 6976580010477886531853211480094904991166773213713048435992821933099125951731164996017292475935752192 3488290005238971953389159864727353528761923696257799746544798357069053379800538702356308293972550841 [3891082383359752,13900105421172436]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n572 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set349 lab106) : False:=by
  exact c.finish FermatRank56Midwindow.set349 lab106 h 166840907614207 33 207918286635812715645230158570256978010141051224262965798164067658755956641768365979709997056 103959143317908216418961800731013255070401100955040381426963960967741829336132028988557194439 [1845829373087180,2692603547674387,5262555299480782]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n570 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set349 lab107) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n571 c (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n572 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n568 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set349 FermatWindowSuccessorSieve.s1325) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369817919487∈X
  · exact n569 c (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n570 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n566 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set349 FermatWindowSuccessorSieve.s1326) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70368206127103∈X
  · exact n567 c (admitChoice h (req 70368206127103 hp) (FermatRank56Midwindow.kill70368206127103 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n568 c (exclude h req hp (by decide +kernel))

end FermatRank58Midwindow
#print axioms FermatRank58Midwindow.n566
