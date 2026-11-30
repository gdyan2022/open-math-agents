import BinaryChildSieveSets10
import BinaryChildSieveSets20
import BinaryChildSieveSets33
import BinaryRank56Clash10
import BinaryRank56Clash11
import BinaryRank56Clash12
import FermatRank60Case1432
import FermatRank60Case1460
import FermatRank60Clash01
import FermatRank60Clash02
import FermatRank60Clash03
import FermatRank60Context
import FermatRank60Sets00
import FermatRank60Sets01
import FermatRank60Sets02
import FermatRank60Sets03
import FermatRank60Sets04
import FermatRank60Sets05
import FermatRank60Sets06
import FermatRank60Sets07
import FermatRank60Sets08
import FermatRank60Sets09
import FermatRank60Sets10
import FermatRank60Sets11
import FermatRank60Sets13
import FermatRank60Sets16
import FermatRank60Sets19
import FermatRank60Tree042

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank60Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1426 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab293 lab627) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1428 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab416 lab670) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1431 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab780 lab780) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1432 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab527 lab527) : False:=by
  exact c.completeState row1432 (by simpa only [row1432_eq] using h) (close1432)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1430 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab527 lab780) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n1431 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1432 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1434 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab580 lab580) : False:=by
  exact c.finish lab580 lab580 h 3000000000000001 33 2028895659861350836613932043291154775615812672811367409992365464055923505378815048214426228756119941332074496 1014447829930676174076002388409236919368376681504131326955518563599859278072811372689221951417018845439850919 [44294985341879662,77731787833261013,395717774816258463]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1435 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s421 FermatWindowSuccessorSieve.s421) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s421 FermatWindowSuccessorSieve.s421 h 3000000000000001 34 1663346293086501725161841268562055824081128409794103726385312541270047653134146927837679976448 831673146543252164011113753705152245187322665143118057837516158693553997330151853424147937369 [21727547994482236,26796580865698273,35628115592727199,54883407775896276]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1433 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s421 lab580) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n1434 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1435 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1429 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s421 lab780) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:828652498124287∈X
  · exact n1430 c (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1433 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1427 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s421 lab795) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n1428 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1429 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1425 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s421 lab808) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163124531071∈X
  · exact n1426 c (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1427 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1423 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s421 lab836) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n1424 c (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1425 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1421 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s421 lab837) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n1422 c (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1423 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1419 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s421 lab838) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369817919487∈X
  · exact n1420 c (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1421 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1417 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s421 FermatWindowSuccessorSieve.s820) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70368206127103∈X
  · exact n1418 c (admitChoice h (req 70368206127103 hp) (FermatRank56Midwindow.kill70368206127103 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1419 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1438 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab43 FermatWindowSuccessorSieve.s1324) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1440 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab105 lab1317) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1442 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab203 lab1569) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1444 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab240 lab843) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1446 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab298 lab1316) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1448 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab369 lab865) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1451 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab508 lab1069) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1453 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab565 lab901) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1455 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab674 lab1560) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1457 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab1312 lab1312) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1459 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab1333 lab1333) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1460 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab421 lab421) : False:=by
  exact c.completeState row1460 (by simpa only [row1460_eq] using h) (close1460)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1458 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab421 lab1333) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:2887385612654527∈X
  · exact n1459 c (admitChoice h (req 2887385612654527 hp) (kill2887385612654527 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1460 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1456 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab421 lab1557) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:2887375299825517∈X
  · exact n1457 c (admitChoice h (req 2887375299825517 hp) (kill2887375299825517 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1458 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1454 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab421 lab1560) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n1455 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1456 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1452 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab421 lab1563) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:980794302729343∈X
  · exact n1453 c (admitChoice h (req 980794302729343 hp) (kill980794302729343 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1454 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1450 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab421 lab1570) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:721835618979967∈X
  · exact n1451 c (admitChoice h (req 721835618979967 hp) (kill721835618979967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1452 c (exclude h req hp (by decide +kernel))

end FermatRank60Midwindow
#print axioms FermatRank60Midwindow.n1450
