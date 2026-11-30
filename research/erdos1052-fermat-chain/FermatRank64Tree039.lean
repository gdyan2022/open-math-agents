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
import FermatMiddleSixteen
import FermatOrdinaryCountContext
import FermatRank58Sets02
import FermatRank60Clash03
import FermatRank60Sets00
import FermatRank60Sets02
import FermatRank60Sets03
import FermatRank60Sets04
import FermatRank60Sets05
import FermatRank60Sets06
import FermatRank60Sets09
import FermatRank60Sets10
import FermatRank60Sets11
import FermatRank60Sets13
import FermatRank60Sets17
import FermatRank62Sets16
import FermatRank62Sets19
import FermatRank64Extra154
import FermatRank64Extra156
import FermatRank64NineGate
import FermatRank64Tree029
import FermatRank64Tree030
import FermatRank64Tree032
import FermatRank64Tree034
import FermatRank64Tree036
import FermatRank64Tree037
import FermatRank64Tree038

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank64Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1222 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set346 FermatRank58Midwindow.lab103) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n1223 c card cover (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1242 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1144 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set346 FermatRank58Midwindow.lab104) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n1145 c card cover (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1222 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1098 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set346 FermatWindowSuccessorSieve.s1231) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369817919487∈X
  · exact n1099 c card cover (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1144 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1030 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set346 FermatWindowSuccessorSieve.s1242) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369549481983∈X
  · exact n1031 c card cover (admitChoice h (req 70369549481983 hp) (FermatRank56Midwindow.kill70369549481983 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1098 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n988 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set346 FermatWindowSuccessorSieve.s1243) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70368206127103∈X
  · exact n989 c card cover (admitChoice h (req 70368206127103 hp) (FermatRank56Midwindow.kill70368206127103 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1030 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n986 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set346 FermatWindowSuccessorSieve.s1310) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:45114726186247∈X
  · exact n987 c card cover (admitChoice h (req 45114726186247 hp) (FermatRank56Midwindow.kill45114726186247 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n988 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n984 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set346 FermatWindowSuccessorSieve.s1311) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:30649354287367∈X
  · exact n985 c card cover (admitChoice h (req 30649354287367 hp) (FermatRank56Midwindow.kill30649354287367 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n986 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n982 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set346 FermatRank56Midwindow.set822) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:7674622441183∈X
  · exact n983 c card cover (admitChoice h (req 7674622441183 hp) (FermatRank56Midwindow.kill7674622441183 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n984 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1296 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s380 FermatWindowSuccessorSieve.s830) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1298 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s391 FermatWindowSuccessorSieve.s1027) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1300 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s442 FermatWindowSuccessorSieve.s1221) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1302 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s473 FermatWindowSuccessorSieve.s1232) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1304 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab28 FermatWindowSuccessorSieve.s1226) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1306 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab79 FermatRank60Midwindow.lab1105) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1308 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab235 FermatRank60Midwindow.lab840) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1310 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab283 FermatRank60Midwindow.lab1095) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1312 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab364 FermatRank60Midwindow.lab861) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1314 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab406 FermatRank60Midwindow.lab1416) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1318 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1330 FermatRank60Midwindow.lab1081) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1320 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1565 FermatRank62Midwindow.lab1565) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1321 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab537 FermatRank60Midwindow.lab537) : False:=by
  exact c.completeState row1321 (by simpa only [same1321] using h) (close1321)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1319 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab537 FermatRank62Midwindow.lab1565) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1443671237959933∈X
  · exact n1320 c card cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1321 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1317 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab537 FermatRank60Midwindow.lab1081) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n1318 c card cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1319 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1324 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab1055 FermatRank60Midwindow.lab1055) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1325 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab749 FermatRank60Midwindow.lab749) : False:=by
  exact c.completeState row1325 (by simpa only [same1325] using h) (close1325)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1323 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab749 FermatRank60Midwindow.lab1055) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1443671237959933∈X
  · exact n1324 c card cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1325 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1327 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab1054 FermatRank60Midwindow.lab1054) : False:=by
  exact c.completeState row1327 (by simpa only [same1327] using h) (close1327)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1328 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab494 FermatRank60Midwindow.lab494) : False:=by
  exact c.completeState row1328 (by simpa only [same1328] using h) (close1328)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1326 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab494 FermatRank60Midwindow.lab1054) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1443671237959933∈X
  · exact n1327 c card cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1328 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1322 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab494 FermatRank60Midwindow.lab1055) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n1323 c card cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1326 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1316 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab494 FermatRank60Midwindow.lab1081) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:828652498124287∈X
  · exact n1317 c card cover (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1322 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1332 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab893 FermatRank60Midwindow.lab893) : False:=by
  exact upper_fail h c.high (by decide +kernel)

end FermatRank64Midwindow
#print axioms FermatRank64Midwindow.n1332
