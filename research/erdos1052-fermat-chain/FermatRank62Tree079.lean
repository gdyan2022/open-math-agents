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
import BinaryRank56Clash11
import BinaryRank56Clash12
import BinaryRank56Sets08
import BinaryRank56Sets20
import BinaryRank56Sets21
import FermatOrdinaryCountContext
import FermatRank58Sets02
import FermatRank60Sets00
import FermatRank60Sets01
import FermatRank60Sets02
import FermatRank60Sets03
import FermatRank60Sets05
import FermatRank60Sets06
import FermatRank60Sets07
import FermatRank60Sets08
import FermatRank60Sets09
import FermatRank60Sets10
import FermatRank62Extra070
import FermatRank62Extra071
import FermatRank62Tree066
import FermatRank62Tree067
import FermatRank62Tree068
import FermatRank62Tree070
import FermatRank62Tree074
import FermatRank62Tree077
import FermatRank62Tree078

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank62Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2522 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set348 FermatRank58Midwindow.lab105) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n2523 c (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2538 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2420 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set348 FermatWindowSuccessorSieve.s1297) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n2421 c (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2522 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2316 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set348 FermatWindowSuccessorSieve.s1298) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369817919487∈X
  · exact n2317 c (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2420 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2228 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set348 FermatWindowSuccessorSieve.s1299) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70368206127103∈X
  · exact n2229 c (admitChoice h (req 70368206127103 hp) (FermatRank56Midwindow.kill70368206127103 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2316 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2200 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set348 FermatWindowSuccessorSieve.s1300) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:61299643920583∈X
  · exact n2201 c (admitChoice h (req 61299643920583 hp) (FermatRank56Midwindow.kill61299643920583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2228 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2188 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set348 FermatRank56Midwindow.set817) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:61298357828293∈X
  · exact n2189 c (admitChoice h (req 61298357828293 hp) (FermatWindowSuccessorSieve.kill61298357828293 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2200 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2186 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set348 FermatRank56Midwindow.set818) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:51791489393023∈X
  · exact n2187 c (admitChoice h (req 51791489393023 hp) (FermatRank56Midwindow.kill51791489393023 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2188 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2184 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set348 FermatRank56Midwindow.set837) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:45114726186247∈X
  · exact n2185 c (admitChoice h (req 45114726186247 hp) (FermatRank56Midwindow.kill45114726186247 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2186 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2182 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set348 FermatRank56Midwindow.set838) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:30649354287367∈X
  · exact n2183 c (admitChoice h (req 30649354287367 hp) (FermatRank56Midwindow.kill30649354287367 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2184 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2180 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set348 FermatRank56Midwindow.set839) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:30649237372927∈X
  · exact n2181 c (admitChoice h (req 30649237372927 hp) (FermatRank56Midwindow.kill30649237372927 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2182 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2178 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set348 FermatRank56Midwindow.set840) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:7674622441183∈X
  · exact n2179 c (admitChoice h (req 7674622441183 hp) (FermatRank56Midwindow.kill7674622441183 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2180 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2581 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s342 FermatWindowSuccessorSieve.s1328) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2583 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s374 FermatWindowSuccessorSieve.s819) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2585 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s387 FermatWindowSuccessorSieve.s1025) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2588 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab17 FermatWindowSuccessorSieve.s820) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2590 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab40 FermatRank60Midwindow.lab838) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2592 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab98 FermatRank60Midwindow.lab700) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2594 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab199 FermatRank60Midwindow.lab612) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2596 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab293 FermatRank60Midwindow.lab627) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2598 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab416 FermatRank60Midwindow.lab670) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2601 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab780 FermatRank60Midwindow.lab780) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2602 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab527 FermatRank60Midwindow.lab527) : False:=by
  exact c.completeState row2602 (by simpa only [same2602] using h) (close2602)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2600 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab527 FermatRank60Midwindow.lab780) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n2601 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2602 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2604 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab580 FermatRank60Midwindow.lab580) : False:=by
  exact c.completeState row2604 (by simpa only [same2604] using h) (close2604)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2605 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s421 FermatWindowSuccessorSieve.s421) : False:=by
  exact c.completeState row2605 (by simpa only [same2605] using h) (close2605)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2603 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s421 FermatRank60Midwindow.lab580) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n2604 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2605 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2599 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s421 FermatRank60Midwindow.lab780) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:828652498124287∈X
  · exact n2600 c (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2603 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2597 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s421 FermatRank60Midwindow.lab795) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n2598 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2599 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2595 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s421 FermatRank60Midwindow.lab808) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163124531071∈X
  · exact n2596 c (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2597 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2593 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s421 FermatRank60Midwindow.lab836) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n2594 c (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2595 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2591 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s421 FermatRank60Midwindow.lab837) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n2592 c (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2593 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2589 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s421 FermatRank60Midwindow.lab838) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369817919487∈X
  · exact n2590 c (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2591 c (exclude h req hp (by decide +kernel))

end FermatRank62Midwindow
#print axioms FermatRank62Midwindow.n2589
