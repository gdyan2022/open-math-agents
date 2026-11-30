import BinaryChildSieveSets10
import BinaryChildSieveSets12
import BinaryChildSieveSets25
import BinaryChildSieveSets32
import BinaryRank56Clash10
import BinaryRank56Clash11
import BinaryRank56Clash12
import FermatOrdinaryCountContext
import FermatRank60Clash01
import FermatRank60Clash02
import FermatRank60Clash03
import FermatRank60Sets01
import FermatRank60Sets02
import FermatRank60Sets03
import FermatRank60Sets04
import FermatRank60Sets05
import FermatRank60Sets06
import FermatRank60Sets07
import FermatRank60Sets08
import FermatRank60Sets11
import FermatRank60Sets14
import FermatRank60Sets16
import FermatRank60Sets17
import FermatRank60Sets18
import FermatRank60Sets19
import FermatRank62Extra059
import FermatRank62Extra060
import FermatRank62Sets16
import FermatRank62Sets18
import FermatRank62Sets19
import FermatRank62Sets20
import FermatRank62Sets21
import FermatRank62Tree067

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank62Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2209 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s420 FermatRank60Midwindow.lab940) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163124531071∈X
  · exact n2210 c (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2211 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2207 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s420 FermatRank60Midwindow.lab941) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n2208 c (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2209 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2205 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s420 FermatRank60Midwindow.lab942) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n2206 c (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2207 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2203 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s420 FermatWindowSuccessorSieve.s1005) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369817919487∈X
  · exact n2204 c (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2205 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2201 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s420 FermatWindowSuccessorSieve.s1006) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70368206127103∈X
  · exact n2202 c (admitChoice h (req 70368206127103 hp) (FermatRank56Midwindow.kill70368206127103 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2203 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2230 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s511 FermatWindowSuccessorSieve.s1290) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2232 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab104 FermatRank60Midwindow.lab1176) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2234 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab202 FermatRank60Midwindow.lab1466) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2236 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab239 FermatRank60Midwindow.lab944) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2238 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab297 FermatRank60Midwindow.lab1175) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2240 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab337 FermatRank60Midwindow.lab1540) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2242 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab368 FermatRank60Midwindow.lab947) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2245 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab507 FermatRank60Midwindow.lab1171) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2247 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab564 FermatRank60Midwindow.lab953) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2249 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab673 FermatRank60Midwindow.lab1377) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2251 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab919 FermatRank60Midwindow.lab1373) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2253 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab1332 FermatRank60Midwindow.lab1332) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2254 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab420 FermatRank60Midwindow.lab420) : False:=by
  exact c.completeState row2254 (by simpa only [same2254] using h) (close2254)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2252 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab420 FermatRank60Midwindow.lab1332) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:2887385612654527∈X
  · exact n2253 c (admitChoice h (req 2887385612654527 hp) (FermatRank60Midwindow.kill2887385612654527 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2254 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2250 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab420 FermatRank60Midwindow.lab1373) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1334745081479167∈X
  · exact n2251 c (admitChoice h (req 1334745081479167 hp) (FermatRank60Midwindow.kill1334745081479167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2252 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2248 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab420 FermatRank60Midwindow.lab1377) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n2249 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2250 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2246 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab420 FermatRank60Midwindow.lab1381) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:980794302729343∈X
  · exact n2247 c (admitChoice h (req 980794302729343 hp) (FermatRank60Midwindow.kill980794302729343 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2248 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2244 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab420 FermatRank60Midwindow.lab1536) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:721835618979967∈X
  · exact n2245 c (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2246 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2259 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab1477 FermatRank60Midwindow.lab1173) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2261 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab1646 lab1646) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2262 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab1334 lab1334) : False:=by
  exact c.completeState row2262 (by simpa only [same2262] using h) (close2262)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2260 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab1334 lab1646) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1443671237959933∈X
  · exact n2261 c (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2262 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2258 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab1334 FermatRank60Midwindow.lab1173) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1334745081479167∈X
  · exact n2259 c (admitChoice h (req 1334745081479167 hp) (FermatRank60Midwindow.kill1334745081479167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2260 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2265 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab1758 lab1758) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2266 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab1447 lab1447) : False:=by
  exact c.completeState row2266 (by simpa only [same2266] using h) (close2266)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2264 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab1447 lab1758) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1443671237959933∈X
  · exact n2265 c (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2266 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2268 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab1569 lab1569) : False:=by
  exact c.completeState row2268 (by simpa only [same2268] using h) (close2268)

end FermatRank62Midwindow
#print axioms FermatRank62Midwindow.n2268
