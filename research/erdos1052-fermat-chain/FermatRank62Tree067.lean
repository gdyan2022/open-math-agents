import BinaryChildSieveSets10
import BinaryChildSieveSets11
import BinaryChildSieveSets14
import BinaryChildSieveSets25
import BinaryRank56Clash10
import BinaryRank56Clash11
import BinaryRank56Clash12
import FermatOrdinaryCountContext
import FermatRank60Clash00
import FermatRank60Clash02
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
import FermatRank60Sets11
import FermatRank62Extra050
import FermatRank62Extra052
import FermatRank62Tree066

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank62Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2192 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab35 FermatRank60Midwindow.lab644) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2194 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab93 FermatRank60Midwindow.lab643) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2196 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab334 FermatRank60Midwindow.lab639) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2198 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab577 FermatRank60Midwindow.lab577) : False:=by
  exact c.completeState row2198 (by simpa only [same2198] using h) (close2198)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2199 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s415 FermatWindowSuccessorSieve.s415) : False:=by
  exact c.completeState row2199 (by simpa only [same2199] using h) (close2199)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2197 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s415 FermatRank60Midwindow.lab577) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n2198 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2199 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2195 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s415 FermatRank60Midwindow.lab639) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163569995743∈X
  · exact n2196 c (admitChoice h (req 207163569995743 hp) (FermatRank60Midwindow.kill207163569995743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2197 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2193 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s415 FermatRank60Midwindow.lab643) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n2194 c (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2195 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2191 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s415 FermatRank60Midwindow.lab644) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369817919487∈X
  · exact n2192 c (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2193 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2189 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s415 FermatWindowSuccessorSieve.s571) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70368206127103∈X
  · exact n2190 c (admitChoice h (req 70368206127103 hp) (FermatRank56Midwindow.kill70368206127103 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2191 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2202 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s458 FermatWindowSuccessorSieve.s1006) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2204 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab39 FermatWindowSuccessorSieve.s1005) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2206 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab97 FermatRank60Midwindow.lab931) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2208 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab198 FermatRank60Midwindow.lab645) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2210 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab292 FermatRank60Midwindow.lab926) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2212 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab335 FermatRank60Midwindow.lab938) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2214 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab415 FermatRank60Midwindow.lab929) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2217 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab779 FermatRank60Midwindow.lab935) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2219 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab922 FermatRank60Midwindow.lab922) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2220 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab526 FermatRank60Midwindow.lab526) : False:=by
  exact c.completeState row2220 (by simpa only [same2220] using h) (close2220)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2218 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab526 FermatRank60Midwindow.lab922) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1334745081479167∈X
  · exact n2219 c (admitChoice h (req 1334745081479167 hp) (FermatRank60Midwindow.kill1334745081479167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2220 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2216 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab526 FermatRank60Midwindow.lab935) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n2217 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2218 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2223 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab923 FermatRank60Midwindow.lab923) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2224 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab579 FermatRank60Midwindow.lab579) : False:=by
  exact c.completeState row2224 (by simpa only [same2224] using h) (close2224)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2222 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab579 FermatRank60Midwindow.lab923) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1334745081479167∈X
  · exact n2223 c (admitChoice h (req 1334745081479167 hp) (FermatRank60Midwindow.kill1334745081479167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2224 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2226 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab918 FermatRank60Midwindow.lab918) : False:=by
  exact c.completeState row2226 (by simpa only [same2226] using h) (close2226)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2227 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s420 FermatWindowSuccessorSieve.s420) : False:=by
  exact c.completeState row2227 (by simpa only [same2227] using h) (close2227)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2225 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s420 FermatRank60Midwindow.lab918) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1334745081479167∈X
  · exact n2226 c (admitChoice h (req 1334745081479167 hp) (FermatRank60Midwindow.kill1334745081479167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2227 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2221 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s420 FermatRank60Midwindow.lab923) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n2222 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2225 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2215 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s420 FermatRank60Midwindow.lab935) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:828652498124287∈X
  · exact n2216 c (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2221 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2213 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s420 FermatRank60Midwindow.lab936) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n2214 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2215 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2211 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s420 FermatRank60Midwindow.lab938) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163569995743∈X
  · exact n2212 c (admitChoice h (req 207163569995743 hp) (FermatRank60Midwindow.kill207163569995743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2213 c (exclude h req hp (by decide +kernel))

end FermatRank62Midwindow
#print axioms FermatRank62Midwindow.n2211
