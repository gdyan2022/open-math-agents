import BinaryChildSieveSets09
import BinaryChildSieveSets11
import BinaryChildSieveSets20
import BinaryChildSieveSets25
import BinaryChildSieveSets30
import BinaryChildSieveSets31
import BinaryChildSieveSets32
import BinaryRank56Clash09
import BinaryRank56Clash10
import BinaryRank56Clash11
import BinaryRank56Clash12
import BinaryRank56Sets08
import BinaryRank56Sets20
import FermatOrdinaryCountContext
import FermatRank58Sets02
import FermatRank60Clash00
import FermatRank60Clash03
import FermatRank60Sets00
import FermatRank60Sets02
import FermatRank60Sets03
import FermatRank60Sets04
import FermatRank60Sets05
import FermatRank60Sets06
import FermatRank60Sets10
import FermatRank60Sets13
import FermatRank60Sets17
import FermatRank60Sets18
import FermatRank62Extra042
import FermatRank62Sets16
import FermatRank62Sets19
import FermatRank62Tree030
import FermatRank62Tree031
import FermatRank62Tree033
import FermatRank62Tree035
import FermatRank62Tree037
import FermatRank62Tree038

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank62Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1295 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab361 FermatRank60Midwindow.lab859) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n1296 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1297 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1299 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab403 FermatRank60Midwindow.lab1415) : False:=by
  exact c.finish FermatRank60Midwindow.lab403 FermatRank60Midwindow.lab1415 h 721835618979967 36 111621873712405714582164553277841341708422081858945612469359001983452811164689683937245317827498344448 55810936856203625727260712100481784198778698461376645833673349212976342117598867454252565680423834457 [2614652697526625,2826409503510091,3091514717771566,3433034144206994,3889569681279594,4530988456073480,5498113247604724]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1300 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set346 FermatRank60Midwindow.lab1420) : False:=by
  exact c.finish FermatRank56Midwindow.set346 FermatRank60Midwindow.lab1420 h 721835618979967 37 207911941618482981961527007218154783748876455908539914468972016095095893674883402767116795904 103955970809243291631187681382240381924194553389094313702783054368597842929389758925616583513 [2136100860164660,2259047127956749,2405404783756700,2582564472944029,2801393516953587,3078552734597143,3440950842795948,3935055451647407]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1298 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set346 FermatRank60Midwindow.lab1424) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n1299 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1300 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1294 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set346 FermatRank60Midwindow.lab1428) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:245191092879871∈X
  · exact n1295 c (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1298 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1286 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set346 FermatRank60Midwindow.lab1442) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163569995743∈X
  · exact n1287 c (admitChoice h (req 207163569995743 hp) (FermatRank60Midwindow.kill207163569995743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1294 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1278 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set346 FermatRank60Midwindow.lab1444) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163124531071∈X
  · exact n1279 c (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1286 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1264 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set346 FermatRank60Midwindow.lab1446) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:180458904744991∈X
  · exact n1265 c (admitChoice h (req 180458904744991 hp) (FermatRank60Midwindow.kill180458904744991 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1278 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1246 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set346 FermatRank58Midwindow.lab103) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n1247 c (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1264 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1172 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set346 FermatRank58Midwindow.lab104) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n1173 c (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1246 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1128 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set346 FermatWindowSuccessorSieve.s1231) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369817919487∈X
  · exact n1129 c (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1172 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1062 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set346 FermatWindowSuccessorSieve.s1242) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369549481983∈X
  · exact n1063 c (admitChoice h (req 70369549481983 hp) (FermatRank56Midwindow.kill70369549481983 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1128 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1022 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set346 FermatWindowSuccessorSieve.s1243) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70368206127103∈X
  · exact n1023 c (admitChoice h (req 70368206127103 hp) (FermatRank56Midwindow.kill70368206127103 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1062 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1020 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set346 FermatWindowSuccessorSieve.s1310) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:45114726186247∈X
  · exact n1021 c (admitChoice h (req 45114726186247 hp) (FermatRank56Midwindow.kill45114726186247 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1022 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1018 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set346 FermatWindowSuccessorSieve.s1311) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:30649354287367∈X
  · exact n1019 c (admitChoice h (req 30649354287367 hp) (FermatRank56Midwindow.kill30649354287367 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1020 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1016 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set346 FermatRank56Midwindow.set822) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:7674622441183∈X
  · exact n1017 c (admitChoice h (req 7674622441183 hp) (FermatRank56Midwindow.kill7674622441183 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1018 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1304 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s380 FermatWindowSuccessorSieve.s830) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1306 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s391 FermatWindowSuccessorSieve.s1027) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1308 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s442 FermatWindowSuccessorSieve.s1221) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1310 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s473 FermatWindowSuccessorSieve.s1232) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1312 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab28 FermatWindowSuccessorSieve.s1226) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1314 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab79 FermatRank60Midwindow.lab1105) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1316 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab235 FermatRank60Midwindow.lab840) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1318 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab283 FermatRank60Midwindow.lab1095) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1320 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab364 FermatRank60Midwindow.lab861) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1322 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab406 FermatRank60Midwindow.lab1416) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1326 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab1330 FermatRank60Midwindow.lab1081) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1328 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab1565 lab1565) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1329 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab537 FermatRank60Midwindow.lab537) : False:=by
  exact c.completeState row1329 (by simpa only [same1329] using h) (close1329)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1327 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab537 lab1565) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1443671237959933∈X
  · exact n1328 c (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1329 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1325 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab537 FermatRank60Midwindow.lab1081) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n1326 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1327 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1332 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab1055 FermatRank60Midwindow.lab1055) : False:=by
  exact upper_fail h c.high (by decide +kernel)

end FermatRank62Midwindow
#print axioms FermatRank62Midwindow.n1332
