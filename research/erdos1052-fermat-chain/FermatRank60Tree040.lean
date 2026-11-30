import BinaryChildSieveSets12
import BinaryChildSieveSets32
import BinaryRank56Clash11
import BinaryRank56Clash12
import FermatRank60Clash00
import FermatRank60Clash01
import FermatRank60Clash02
import FermatRank60Context
import FermatRank60Sets02
import FermatRank60Sets03
import FermatRank60Sets04
import FermatRank60Sets05
import FermatRank60Sets06
import FermatRank60Sets07
import FermatRank60Sets08
import FermatRank60Sets11
import FermatRank60Sets13
import FermatRank60Sets14
import FermatRank60Sets17
import FermatRank60Sets19
import FermatRank60Tree039

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank60Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1338 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab501 lab1170) : False:=by
  exact c.finish lab501 lab1170 h 1219767446077951 33 490940665038068558467566094117223324270296448047443077683534573059939589704722037071928040225024009621601775517696 245470332519034838999330912923146033628463962548081893662964048383407685456588594907676868329669874181561876606803 [14471274632766896,21909536135121439,48382855566132808]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1336 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab501 lab1174) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:828652498124287∈X
  · exact n1337 c (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1338 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1340 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab532 lab956) : False:=by
  exact c.finish lab532 lab956 h 980756872896511 33 1963762660152274233870264376468893297081185792189772310734138292239758358818888148287712160900096038486407102070784 981881330076139531340203374208929957152790694294352521166643406606558272447944164568254847346559253710851398268877 [13420318023353243,22232451756089349,73859336540368946]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1342 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab549 lab949) : False:=by
  exact c.finish lab549 lab949 h 1219767446077951 33 31420202562436387741924230023502292753298972675036356971746212675836133741102210372603394574401536615782513633132544 15710101281218235441711041416603188763393740393146190744076831637784324755576608415652450477713832801772892630150779 [12471109029043832,17521885212182311,30801052971633837]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1344 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab561 lab952) : False:=by
  exact c.finish lab561 lab952 h 1219767446077951 33 490940665038068558467566094117223324270296448047443077683534573059939589704722037071928040225024009621601775517696 245470332519034928786286654615465373932030864701569997714356673034814862300795024478448403967138101537415570986539 [12470925642097566,17521511892383469,30799862192444849]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1345 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s492 lab1376) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s492 lab1376 h 1219767446077951 34 3835473945609910613027860110290807220861691000370649044402613852030778044568140914624437814258000075168763871232 1917736972804962336432538856483577156806341381153765156941178691806827043825337899447570380409767648960043914829 [9275079941001821,11595595412935458,15794047290951582,25699452386162311,77635134737069894]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1343 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s492 lab1380) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:980794302729343∈X
  · exact n1344 c (admitChoice h (req 980794302729343 hp) (kill980794302729343 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1345 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1341 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s492 lab1384) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:980756872896511∈X
  · exact n1342 c (admitChoice h (req 980756872896511 hp) (kill980756872896511 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1343 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1339 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s492 lab1386) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:828652498124287∈X
  · exact n1340 c (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1341 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1335 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s492 lab1545) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:721835618979967∈X
  · exact n1336 c (admitChoice h (req 721835618979967 hp) (kill721835618979967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1339 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1321 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s492 lab1547) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n1322 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1335 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1319 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s492 lab1549) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:245191092879871∈X
  · exact n1320 c (admitChoice h (req 245191092879871 hp) (kill245191092879871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1321 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1317 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s492 lab1551) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163569995743∈X
  · exact n1318 c (admitChoice h (req 207163569995743 hp) (kill207163569995743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1319 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1315 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s492 lab1553) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163124531071∈X
  · exact n1316 c (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1317 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1313 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s492 lab1555) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:180458904744991∈X
  · exact n1314 c (admitChoice h (req 180458904744991 hp) (kill180458904744991 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1315 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1311 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s492 lab1556) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n1312 c (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1313 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1309 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s492 FermatWindowSuccessorSieve.s1298) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n1310 c (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1311 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1349 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab268 lab649) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1351 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab346 lab1152) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1353 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab393 lab659) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1355 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab505 lab1065) : False:=by
  exact c.finish lab505 lab1065 h 1219767446077951 32 479426927726877759768134489273269950612615357355941788176849911894595934221923651869987862953774762588805005312 239713463863439081980312002403149419750760292215703181562462093186265794593248458128583505131453710923404837637 [37956325476627948,1333572623607257233]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1356 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab216 lab910) : False:=by
  exact c.finish lab216 lab910 h 980756872896511 33 3745522872866232498188550697447421489161057479343295220131639936676530736108778530234280179326365332725039104 1872761436433120422414281196439611376804770471298816679223966248922636973827356745083662173273073971196800091 [14808624144732813,26472304700004642,163856601738299188]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1354 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab216 lab1143) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:721835618979967∈X
  · exact n1355 c (admitChoice h (req 721835618979967 hp) (kill721835618979967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1356 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1352 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab216 lab1146) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:245191092879871∈X
  · exact n1353 c (admitChoice h (req 245191092879871 hp) (kill245191092879871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1354 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1350 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab216 lab1152) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163569995743∈X
  · exact n1351 c (admitChoice h (req 207163569995743 hp) (kill207163569995743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1352 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1348 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab216 lab1153) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:180458904744991∈X
  · exact n1349 c (admitChoice h (req 180458904744991 hp) (kill180458904744991 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1350 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1359 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab350 lab932) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1361 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab456 lab930) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1362 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab256 lab924) : False:=by
  exact c.finish lab256 lab924 h 1219767446077951 33 58523794888534882784196104647615960768141523114738987814556874010570792751699664534910627801974458323828736 29261897444267519835555799408512506339089905272605868865925422699926128099961153006052714178310572509391603 [12310046540455001,17195898940625693,29776758422931740]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1360 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab256 lab930) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n1361 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1362 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1358 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab256 lab932) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163569995743∈X
  · exact n1359 c (admitChoice h (req 207163569995743 hp) (kill207163569995743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1360 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1365 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab398 lab934) : False:=by
  exact upper_fail h c.high (by decide +kernel)

end FermatRank60Midwindow
#print axioms FermatRank60Midwindow.n1365
