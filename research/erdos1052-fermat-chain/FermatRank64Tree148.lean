import BinaryChildSieveClash01
import BinaryChildSieveSets08
import BinaryChildSieveSets09
import BinaryChildSieveSets10
import BinaryChildSieveSets20
import BinaryChildSieveSets25
import BinaryChildSieveSets32
import BinaryChildSieveSets33
import BinaryRank56Clash09
import BinaryRank56Clash10
import BinaryRank56Sets06
import BinaryRank56Sets08
import BinaryRank56Sets20
import FermatMiddleSixteen
import FermatOrdinaryCountContext
import FermatRank64NineGate
import FermatRank64Tree103
import FermatRank64Tree104
import FermatRank64Tree105
import FermatRank64Tree110
import FermatRank64Tree123
import FermatRank64Tree129
import FermatRank64Tree130
import FermatRank64Tree134
import FermatRank64Tree143
import FermatRank64Tree147

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank64Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4344 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set352 FermatWindowSuccessorSieve.s1282) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70368206127103∈X
  · exact n4345 c card cover (admitChoice h (req 70368206127103 hp) (FermatRank56Midwindow.kill70368206127103 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4630 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4220 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set352 FermatWindowSuccessorSieve.s1283) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:61299643920583∈X
  · exact n4221 c card cover (admitChoice h (req 61299643920583 hp) (FermatRank56Midwindow.kill61299643920583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4344 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4186 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set352 FermatWindowSuccessorSieve.s1284) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:61298357828293∈X
  · exact n4187 c card cover (admitChoice h (req 61298357828293 hp) (FermatWindowSuccessorSieve.kill61298357828293 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4220 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3994 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set352 FermatWindowSuccessorSieve.s1285) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:51791682765247∈X
  · exact n3995 c card cover (admitChoice h (req 51791682765247 hp) (FermatRank56Midwindow.kill51791682765247 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4186 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3592 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set352 FermatWindowSuccessorSieve.s1286) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:51791489393023∈X
  · exact n3593 c card cover (admitChoice h (req 51791489393023 hp) (FermatRank56Midwindow.kill51791489393023 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3994 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3430 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set352 FermatWindowSuccessorSieve.s1315) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:45114726186247∈X
  · exact n3431 c card cover (admitChoice h (req 45114726186247 hp) (FermatRank56Midwindow.kill45114726186247 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3592 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3394 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set352 FermatWindowSuccessorSieve.s1316) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:30649354287367∈X
  · exact n3395 c card cover (admitChoice h (req 30649354287367 hp) (FermatRank56Midwindow.kill30649354287367 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3430 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3362 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set352 FermatWindowSuccessorSieve.s1317) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:30649237372927∈X
  · exact n3363 c card cover (admitChoice h (req 30649237372927 hp) (FermatRank56Midwindow.kill30649237372927 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3394 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3296 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set352 FermatRank56Midwindow.set831) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:25895446249471∈X
  · exact n3297 c card cover (admitChoice h (req 25895446249471 hp) (FermatRank56Midwindow.kill25895446249471 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3362 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4789 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s368 FermatWindowSuccessorSieve.s818) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4791 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s379 FermatWindowSuccessorSieve.s1002) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4793 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s390 FermatWindowSuccessorSieve.s1034) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4795 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s396 FermatWindowSuccessorSieve.s1287) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4796 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s355 FermatWindowSuccessorSieve.s1291) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4794 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s355 FermatWindowSuccessorSieve.s1292) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:51791489393023∈X
  · exact n4795 c card cover (admitChoice h (req 51791489393023 hp) (FermatRank56Midwindow.kill51791489393023 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4796 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4792 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s355 FermatWindowSuccessorSieve.s1318) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:45114726186247∈X
  · exact n4793 c card cover (admitChoice h (req 45114726186247 hp) (FermatRank56Midwindow.kill45114726186247 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4794 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4790 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s355 FermatWindowSuccessorSieve.s1319) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:30649354287367∈X
  · exact n4791 c card cover (admitChoice h (req 30649354287367 hp) (FermatRank56Midwindow.kill30649354287367 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4792 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4788 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s355 FermatWindowSuccessorSieve.s1320) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:30649237372927∈X
  · exact n4789 c card cover (admitChoice h (req 30649237372927 hp) (FermatRank56Midwindow.kill30649237372927 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4790 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4798 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s366 FermatWindowSuccessorSieve.s821) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4801 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s398 FermatWindowSuccessorSieve.s822) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4802 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s371 FermatWindowSuccessorSieve.s1003) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4800 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s371 FermatWindowSuccessorSieve.s1004) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:51791489393023∈X
  · exact n4801 c card cover (admitChoice h (req 51791489393023 hp) (FermatRank56Midwindow.kill51791489393023 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4802 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4804 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s385 FermatWindowSuccessorSieve.s1035) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4806 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s393 FermatWindowSuccessorSieve.s1288) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4808 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s402 FermatWindowSuccessorSieve.s1293) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s402 FermatWindowSuccessorSieve.s1293 h 61298357828293 39 436042904040040254247726364871005810171219650370704703664456912068860452173810348838792130465890304 218021452020053492160594840407592253213357830824489958271675644026049861059233390860106406992146547 [254842717458011,277936418516103,307287872205131,345839213141461,398719699609102,475741957610564,598328340812031,823892622058772,1376165396026325,4828809563183882]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4809 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set255 FermatWindowSuccessorSieve.s1294) : False:=by
  exact c.finish FermatRank56Midwindow.set255 FermatWindowSuccessorSieve.s1294 h 61298357828293 40 103959143317906357822615079285128489005070525612131482899082033829377978320884182989854998528 51979571658962137262358541334959273692142826932761842786205761123682858635617262174234934811 [232094372560449,249951873522827,271979551542128,299831279489002,336168715648966,385566871373558,456610070401108,567516078071475,764919243325929,1214693995495401,3258326609802159]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4807 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set255 FermatWindowSuccessorSieve.s1295) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:51791682765247∈X
  · exact n4808 c card cover (admitChoice h (req 51791682765247 hp) (FermatRank56Midwindow.kill51791682765247 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4809 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4805 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set255 FermatWindowSuccessorSieve.s1296) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:51791489393023∈X
  · exact n4806 c card cover (admitChoice h (req 51791489393023 hp) (FermatRank56Midwindow.kill51791489393023 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4807 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4803 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set255 FermatWindowSuccessorSieve.s1321) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:45114726186247∈X
  · exact n4804 c card cover (admitChoice h (req 45114726186247 hp) (FermatRank56Midwindow.kill45114726186247 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4805 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4799 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set255 FermatWindowSuccessorSieve.s1322) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:30649354287367∈X
  · exact n4800 c card cover (admitChoice h (req 30649354287367 hp) (FermatRank56Midwindow.kill30649354287367 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4803 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4797 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set255 FermatWindowSuccessorSieve.s1323) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:30649237372927∈X
  · exact n4798 c card cover (admitChoice h (req 30649237372927 hp) (FermatRank56Midwindow.kill30649237372927 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4799 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4787 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set255 FermatRank56Midwindow.set835) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:25895446249471∈X
  · exact n4788 c card cover (admitChoice h (req 25895446249471 hp) (FermatRank56Midwindow.kill25895446249471 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4797 c card cover (exclude h req hp (by decide +kernel))

end FermatRank64Midwindow
#print axioms FermatRank64Midwindow.n4787
