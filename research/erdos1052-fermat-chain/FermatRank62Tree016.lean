import BinaryRank56Clash11
import BinaryRank56Clash12
import BinaryRank56Sets09
import BinaryRank56Sets11
import BinaryRank56Sets12
import BinaryRank56Sets17
import BinaryRank56Sets18
import FermatOrdinaryCountContext
import FermatRank58Clash00
import FermatRank58Sets00
import FermatRank58Sets01
import FermatRank60Clash03
import FermatRank60Sets14
import FermatRank60Sets15
import FermatRank62Extra017
import FermatRank62Extra018
import FermatRank62Extra019
import FermatRank62Tree015

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank62Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n563 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab49 FermatRank58Midwindow.lab49) : False:=by
  exact c.completeState row563 (by simpa only [same563] using h) (close563)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n565 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab55 FermatRank58Midwindow.lab55) : False:=by
  exact c.completeState row565 (by simpa only [same565] using h) (close565)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n566 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set399 FermatRank56Midwindow.set399) : False:=by
  exact c.completeState row566 (by simpa only [same566] using h) (close566)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n564 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set399 FermatRank58Midwindow.lab55) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:2325376196328721∈X
  · exact n565 c (admitChoice h (req 2325376196328721 hp) (FermatRank60Midwindow.kill2325376196328721 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n566 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n562 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set399 FermatRank58Midwindow.lab61) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1899534375366751∈X
  · exact n563 c (admitChoice h (req 1899534375366751 hp) (FermatRank58Midwindow.kill1899534375366751 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n564 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n556 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set399 FermatRank56Midwindow.set703) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n557 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n562 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n569 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab1198 FermatRank60Midwindow.lab1198) : False:=by
  exact c.completeState row569 (by simpa only [same569] using h) (close569)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n571 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab1234 FermatRank60Midwindow.lab1234) : False:=by
  exact c.completeState row571 (by simpa only [same571] using h) (close571)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n572 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab34 FermatRank58Midwindow.lab34) : False:=by
  exact c.completeState row572 (by simpa only [same572] using h) (close572)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n570 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab34 FermatRank60Midwindow.lab1234) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:2325376196328721∈X
  · exact n571 c (admitChoice h (req 2325376196328721 hp) (FermatRank60Midwindow.kill2325376196328721 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n572 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n568 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab34 FermatRank56Midwindow.set691) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1899534375366751∈X
  · exact n569 c (admitChoice h (req 1899534375366751 hp) (FermatRank58Midwindow.kill1899534375366751 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n570 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n574 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab1195 FermatRank60Midwindow.lab1195) : False:=by
  exact c.completeState row574 (by simpa only [same574] using h) (close574)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n576 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab1231 FermatRank60Midwindow.lab1231) : False:=by
  exact c.completeState row576 (by simpa only [same576] using h) (close576)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n577 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set369 FermatRank56Midwindow.set369) : False:=by
  exact c.completeState row577 (by simpa only [same577] using h) (close577)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n575 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set369 FermatRank60Midwindow.lab1231) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:2325376196328721∈X
  · exact n576 c (admitChoice h (req 2325376196328721 hp) (FermatRank60Midwindow.kill2325376196328721 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n577 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n573 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set369 FermatRank58Midwindow.lab59) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1899534375366751∈X
  · exact n574 c (admitChoice h (req 1899534375366751 hp) (FermatRank58Midwindow.kill1899534375366751 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n575 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n567 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set369 FermatRank56Midwindow.set691) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n568 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n573 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n555 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set369 FermatRank56Midwindow.set703) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:828652498124287∈X
  · exact n556 c (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n567 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n553 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set369 FermatRank56Midwindow.set705) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:323137607512171∈X
  · exact n554 c (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n555 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n551 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set369 FermatRank56Midwindow.set707) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n552 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n553 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n549 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set369 FermatRank56Midwindow.set709) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163124531071∈X
  · exact n550 c (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n551 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n547 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set369 FermatRank56Midwindow.set712) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:200613794127871∈X
  · exact n548 c (admitChoice h (req 200613794127871 hp) (FermatRank56Midwindow.kill200613794127871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n549 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n545 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set369 FermatRank56Midwindow.set715) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n546 c (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n547 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n543 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set369 FermatRank56Midwindow.set720) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n544 c (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n545 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n541 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set369 FermatRank56Midwindow.set724) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369817919487∈X
  · exact n542 c (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n543 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n580 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set382 FermatRank56Midwindow.set701) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n582 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set386 FermatRank56Midwindow.set518) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n584 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set390 FermatRank56Midwindow.set690) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n586 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set392 FermatRank56Midwindow.set695) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n588 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set395 FermatRank56Midwindow.set697) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n590 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set398 FermatRank56Midwindow.set447) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n594 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab1216 FermatRank60Midwindow.lab1216) : False:=by
  exact upper_fail h c.high (by decide +kernel)

end FermatRank62Midwindow
#print axioms FermatRank62Midwindow.n594
