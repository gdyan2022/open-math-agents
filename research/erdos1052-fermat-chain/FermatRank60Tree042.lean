import BinaryChildSieveClash01
import BinaryChildSieveSets08
import BinaryChildSieveSets09
import BinaryChildSieveSets20
import BinaryChildSieveSets25
import BinaryChildSieveSets32
import BinaryChildSieveSets33
import BinaryRank56Clash09
import BinaryRank56Clash10
import BinaryRank56Clash11
import BinaryRank56Sets08
import BinaryRank56Sets20
import BinaryRank56Sets21
import FermatRank58Sets02
import FermatRank60Clash00
import FermatRank60Context
import FermatRank60Sets00
import FermatRank60Sets01
import FermatRank60Sets02
import FermatRank60Sets03
import FermatRank60Sets04
import FermatRank60Sets07
import FermatRank60Sets08
import FermatRank60Sets10
import FermatRank60Sets11
import FermatRank60Sets14
import FermatRank60Sets19
import FermatRank60Tree036
import FermatRank60Tree037
import FermatRank60Tree038
import FermatRank60Tree039
import FermatRank60Tree040
import FermatRank60Tree041

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank60Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1398 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab348 lab939) : False:=by
  exact c.finish lab348 lab939 h 281474439839743 33 55812640083823092254825691840759239929334185709704387487942575464793007613849319968138339807486017536 27906320041911755643685226764563794179603917357110735203846116676267711817268053064420412748272246573 [4395403521255494,8090773124019203,77037354071982720]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1399 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab233 lab937) : False:=by
  exact c.finish lab233 lab937 h 281474439839743 34 1744145002619471632963302870023726247791693303428262108998205483274781487932791249004323118983938048 872072501309746573449412766263729666392584056243922056427342053081434429304644311675140886057610637 [2756396198482417,3757589401811601,6119125155033681,18487757882551240]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1397 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab233 lab939) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163569995743∈X
  · exact n1398 c (admitChoice h (req 207163569995743 hp) (kill207163569995743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1399 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1393 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab233 lab943) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163124531071∈X
  · exact n1394 c (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1397 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1402 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab354 lab1180) : False:=by
  exact c.finish lab354 lab1180 h 245191092879871 33 223250560335292369019302767363036959717336742838817549951770301859172030455397279872553359229944070144 111625280167647102310234290602884500191976813222967623444654788967307188228103028233240410103636259347 [4013545332326215,7722556615641915,475067544154716357]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1403 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab280 lab1179) : False:=by
  exact c.finish lab280 lab1179 h 245191092879871 34 6976580010477886531853211480094904991166773213713048435992821933099125951731164996017292475935752192 3488290005238988785531819300836612882918267842808762127668038790972480485832459201986519405219281843 [2605511616844884,3678597999735869,6540814034183931,38087944424199707]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1401 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab280 lab1180) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163569995743∈X
  · exact n1402 c (admitChoice h (req 207163569995743 hp) (kill207163569995743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1403 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1405 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab332 lab1550) : False:=by
  exact c.finish lab332 lab1550 h 245191092879871 34 1744145002619471632963302870023726247791693303428262108998205483274781487932791249004323118983938048 872072501309747196392006730905079299017337211871355510832266693873034444259946743738973210050535443 [2605509544346533,3678593743382792,6540800157038746,38087458693821515]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1407 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab362 lab946) : False:=by
  exact c.finish lab362 lab946 h 281474439839743 34 27906320041911546127412845920379619964667092854852193743971287732396503806924659984069169903743008768 13953160020955965588332574094155809537746119748347187010746345712002677548540361639873406573573370797 [2464139004950399,3221019807484133,4781484665721702,9873361297506574]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1408 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set348 lab1546) : False:=by
  exact c.finish FermatRank56Midwindow.set348 lab1546 h 281474439839743 35 54504531331858488530103214688241445243490415732133190906193921352336921497899726531385097468248064 27252265665929731436758005024984922021298284555099374298877604241243875237827189299690257440991667 [1957891408268534,2373695982000566,3063801275388888,4433230150369708,8457253335723688,266023004815555888]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1406 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set348 lab1548) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:245191092879871∈X
  · exact n1407 c (admitChoice h (req 245191092879871 hp) (kill245191092879871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1408 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1404 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set348 lab1550) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163569995743∈X
  · exact n1405 c (admitChoice h (req 207163569995743 hp) (kill207163569995743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1406 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1400 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set348 lab1552) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163124531071∈X
  · exact n1401 c (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1404 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1392 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set348 lab1554) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:180458904744991∈X
  · exact n1393 c (admitChoice h (req 180458904744991 hp) (kill180458904744991 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1400 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1380 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set348 FermatRank58Midwindow.lab105) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n1381 c (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1392 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1346 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set348 FermatWindowSuccessorSieve.s1297) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n1347 c (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1380 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1308 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set348 FermatWindowSuccessorSieve.s1298) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369817919487∈X
  · exact n1309 c (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1346 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1272 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set348 FermatWindowSuccessorSieve.s1299) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70368206127103∈X
  · exact n1273 c (admitChoice h (req 70368206127103 hp) (FermatRank56Midwindow.kill70368206127103 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1308 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1244 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set348 FermatWindowSuccessorSieve.s1300) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:61299643920583∈X
  · exact n1245 c (admitChoice h (req 61299643920583 hp) (FermatRank56Midwindow.kill61299643920583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1272 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1232 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set348 FermatRank56Midwindow.set817) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:61298357828293∈X
  · exact n1233 c (admitChoice h (req 61298357828293 hp) (FermatWindowSuccessorSieve.kill61298357828293 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1244 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1230 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set348 FermatRank56Midwindow.set818) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:51791489393023∈X
  · exact n1231 c (admitChoice h (req 51791489393023 hp) (FermatRank56Midwindow.kill51791489393023 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1232 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1228 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set348 FermatRank56Midwindow.set837) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:45114726186247∈X
  · exact n1229 c (admitChoice h (req 45114726186247 hp) (FermatRank56Midwindow.kill45114726186247 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1230 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1226 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set348 FermatRank56Midwindow.set838) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:30649354287367∈X
  · exact n1227 c (admitChoice h (req 30649354287367 hp) (FermatRank56Midwindow.kill30649354287367 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1228 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1224 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set348 FermatRank56Midwindow.set839) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:30649237372927∈X
  · exact n1225 c (admitChoice h (req 30649237372927 hp) (FermatRank56Midwindow.kill30649237372927 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1226 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1222 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set348 FermatRank56Midwindow.set840) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:7674622441183∈X
  · exact n1223 c (admitChoice h (req 7674622441183 hp) (FermatRank56Midwindow.kill7674622441183 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1224 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1411 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s342 FermatWindowSuccessorSieve.s1328) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1413 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s374 FermatWindowSuccessorSieve.s819) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1415 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s387 FermatWindowSuccessorSieve.s1025) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1418 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab17 FermatWindowSuccessorSieve.s820) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1420 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab40 lab838) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1422 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab98 lab700) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1424 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab199 lab612) : False:=by
  exact upper_fail h c.high (by decide +kernel)

end FermatRank60Midwindow
#print axioms FermatRank60Midwindow.n1424
