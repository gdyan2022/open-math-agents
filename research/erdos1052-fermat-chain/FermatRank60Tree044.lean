import BinaryChildSieveSets10
import BinaryChildSieveSets33
import BinaryRank56Clash11
import BinaryRank56Clash12
import FermatRank60Case1490
import FermatRank60Clash00
import FermatRank60Clash01
import FermatRank60Clash02
import FermatRank60Clash03
import FermatRank60Context
import FermatRank60Sets01
import FermatRank60Sets02
import FermatRank60Sets03
import FermatRank60Sets04
import FermatRank60Sets05
import FermatRank60Sets06
import FermatRank60Sets07
import FermatRank60Sets08
import FermatRank60Sets10
import FermatRank60Sets11
import FermatRank60Sets13
import FermatRank60Sets16
import FermatRank60Sets19
import FermatRank60Tree043

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank60Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1463 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab541 lab1084) : False:=by
  exact c.finish lab541 lab1084 h 1219767446077951 32 1786004482682338952154422138904295677738693942710540399614162414873376243643178238980426873839552561152 893002241341170436093360259513436548602183130155137739821207646857698899104605491749688261251244968721 [29766240648166475,121466226042097432]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1464 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab498 lab1058) : False:=by
  exact c.finish lab498 lab1058 h 1219767446077951 33 3488290005238943265926605740047452495583386606856524217996410966549562975865582498008646237967876096 1744145002619475612791494924624539538844844194542601549279223226420916301158344580763407200285846417 [14462128089184873,21887922903208127,48274193792050212]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1462 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab498 lab1084) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:828652498124287∈X
  · exact n1463 c (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1464 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1465 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s437 lab1565) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s437 lab1565 h 828652498124287 34 27252265665929244265051607344120722621745207866066595453096960676168460748949863265692548734124032 13626132832964672101991536108266408580254258359921792358564778173118489578039179451776301717975631 [9271432254279011,13412451388584526,25526038491264341,661779625090253909]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1461 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s437 lab1571) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:721835618979967∈X
  · exact n1462 c (admitChoice h (req 721835618979967 hp) (kill721835618979967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1465 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1449 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s437 lab1572) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n1450 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1461 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1447 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s437 lab1573) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:245191092879871∈X
  · exact n1448 c (admitChoice h (req 245191092879871 hp) (kill245191092879871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1449 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1445 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s437 lab1574) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163124531071∈X
  · exact n1446 c (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1447 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1443 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s437 lab1575) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:180458904744991∈X
  · exact n1444 c (admitChoice h (req 180458904744991 hp) (kill180458904744991 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1445 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1441 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s437 lab1576) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n1442 c (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1443 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1439 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s437 lab1577) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n1440 c (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1441 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1437 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s437 FermatWindowSuccessorSieve.s1324) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369817919487∈X
  · exact n1438 c (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1439 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1468 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab124 lab1327) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1470 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab209 lab1581) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1472 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab248 lab847) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1474 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab310 lab1323) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1476 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab375 lab868) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1479 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab510 lab1070) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1481 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab553 lab891) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1483 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab567 lab902) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1485 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab676 lab1561) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1487 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab1313 lab1313) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1489 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab1335 lab1335) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1490 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab428 lab428) : False:=by
  exact c.completeState row1490 (by simpa only [row1490_eq] using h) (close1490)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1488 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab428 lab1335) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:2887385612654527∈X
  · exact n1489 c (admitChoice h (req 2887385612654527 hp) (kill2887385612654527 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1490 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1486 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab428 lab1558) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:2887375299825517∈X
  · exact n1487 c (admitChoice h (req 2887375299825517 hp) (kill2887375299825517 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1488 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1484 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab428 lab1561) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n1485 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1486 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1482 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab428 lab1564) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:980794302729343∈X
  · exact n1483 c (admitChoice h (req 980794302729343 hp) (kill980794302729343 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1484 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1480 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab428 lab1567) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:980756872896511∈X
  · exact n1481 c (admitChoice h (req 980756872896511 hp) (kill980756872896511 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1482 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1478 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab428 lab1582) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:721835618979967∈X
  · exact n1479 c (admitChoice h (req 721835618979967 hp) (kill721835618979967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1480 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1493 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab545 lab1087) : False:=by
  exact c.finish lab545 lab1087 h 1219767446077951 32 958868486402477653256965027572701805215422750092662261100653463007694511142035228656109453564500018792190967808 479434243201239342197146637594170951867010827486987496854182960262494364686469987040056203964417210772300713063 [29757230898648023,121311507616817307]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1494 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab502 lab1061) : False:=by
  exact c.finish lab502 lab1061 h 1219767446077951 33 1872790012504839166517509819477933213311372558774730978712213794936903342074287555968963776493164099203497984 936395006252421720250141939260372374838868485844604497857773425037645450145957537233099019481254853504280551 [14460065395622970,21883050888009376,48249737282132259]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatRank60Midwindow
#print axioms FermatRank60Midwindow.n1494
