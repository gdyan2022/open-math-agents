import BinaryChildSieveSets09
import BinaryChildSieveSets20
import BinaryChildSieveSets25
import BinaryChildSieveSets30
import BinaryChildSieveSets31
import BinaryChildSieveSets32
import BinaryRank56Clash08
import BinaryRank56Clash09
import BinaryRank56Clash10
import BinaryRank56Clash11
import BinaryRank56Sets05
import BinaryRank56Sets08
import BinaryRank56Sets20
import FermatRank58Context
import FermatRank58Tree028

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank58Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n502 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set346 FermatWindowSuccessorSieve.s1231) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369817919487∈X
  · exact n503 c (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n504 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n500 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set346 FermatWindowSuccessorSieve.s1242) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369549481983∈X
  · exact n501 c (admitChoice h (req 70369549481983 hp) (FermatRank56Midwindow.kill70369549481983 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n502 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n498 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set346 FermatWindowSuccessorSieve.s1243) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70368206127103∈X
  · exact n499 c (admitChoice h (req 70368206127103 hp) (FermatRank56Midwindow.kill70368206127103 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n500 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n496 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set346 FermatWindowSuccessorSieve.s1310) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:45114726186247∈X
  · exact n497 c (admitChoice h (req 45114726186247 hp) (FermatRank56Midwindow.kill45114726186247 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n498 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n494 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set346 FermatWindowSuccessorSieve.s1311) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:30649354287367∈X
  · exact n495 c (admitChoice h (req 30649354287367 hp) (FermatRank56Midwindow.kill30649354287367 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n496 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n492 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set346 FermatRank56Midwindow.set822) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:7674622441183∈X
  · exact n493 c (admitChoice h (req 7674622441183 hp) (FermatRank56Midwindow.kill7674622441183 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n494 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n509 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s363 FermatWindowSuccessorSieve.s1302) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s363 FermatWindowSuccessorSieve.s1302 h 348165809461348 32 41076453741666646956136365932050241153762505222888494597606290963277243626541069882062635032712839168 20538226870833382467854981986692761955617938117391901004662592498517590830164686258067773848609904369 [11141305902763142,4633691869520314713455460424935]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n511 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s375 FermatWindowSuccessorSieve.s837) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s375 FermatWindowSuccessorSieve.s837 h 112842514122647 32 156694235769907558273835624435616459479379673854402521505761302807911848550953177955866375094272 78347117884954473441883401692058902096774254956170269440844906014426108929870875616702307382783 [3610960451924717,671138710504953134604080847124]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n513 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s388 FermatWindowSuccessorSieve.s1031) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s388 FermatWindowSuccessorSieve.s1031 h 51791682765247 32 156694235769907558273835624435616459479379673854402521505761302807911848550953177955866375094272 78347117884955293062687502572893947809365445848388497121941816959759553488545918545850774084223 [1656030845443202,2040538094551902511]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n514 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set350 FermatWindowSuccessorSieve.s1240) : False:=by
  exact c.finish FermatRank56Midwindow.set350 FermatWindowSuccessorSieve.s1240 h 51791682765247 33 19586779471238444784229453054452057434922459231800315188220162850988981068869147244483296886784 9793389735619628710286329283320494125990695806978488498080078369626366448997649890241364743529 [795391109387576,1442682443420371,10790926311104785]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n512 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set350 FermatWindowSuccessorSieve.s1303) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:45114726186247∈X
  · exact n513 c (admitChoice h (req 45114726186247 hp) (FermatRank56Midwindow.kill45114726186247 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n514 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n510 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set350 FermatWindowSuccessorSieve.s1304) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:30649354287367∈X
  · exact n511 c (admitChoice h (req 30649354287367 hp) (FermatRank56Midwindow.kill30649354287367 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n512 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n508 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set350 FermatRank56Midwindow.set819) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:25895446249471∈X
  · exact n509 c (admitChoice h (req 25895446249471 hp) (FermatRank56Midwindow.kill25895446249471 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n510 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n515 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set237 FermatRank56Midwindow.set820) : False:=by
  exact c.finish FermatRank56Midwindow.set237 FermatRank56Midwindow.set820 h 25895446249471 34 396560557591405834124616636692342345712426101510124043405479461851302897786871724638208 198280278795736979352311155056170325734924725656122638893749115232872419274884063338129 [197917681943686,247800276569301,338427599520852,554183923319818]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n507 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set237 FermatRank56Midwindow.set821) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:7674622441183∈X
  · exact n508 c (admitChoice h (req 7674622441183 hp) (FermatRank56Midwindow.kill7674622441183 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n515 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n491 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set237 FermatRank56Midwindow.set823) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:6473861562367∈X
  · exact n492 c (admitChoice h (req 6473861562367 hp) (FermatRank56Midwindow.kill6473861562367 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n507 c (exclude h req hp (by decide +kernel))

end FermatRank58Midwindow
#print axioms FermatRank58Midwindow.n491
