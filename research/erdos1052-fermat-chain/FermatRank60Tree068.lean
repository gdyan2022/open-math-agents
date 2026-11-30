import BinaryChildSieveSets23
import BinaryRank56Clash02
import BinaryRank56Clash03
import BinaryRank56Clash04
import BinaryRank56Clash05
import BinaryRank56Sets00
import BinaryRank56Sets01
import BinaryRank56Sets02
import BinaryRank56Sets04
import BinaryRank56Sets05
import BinaryRank56Sets11
import BinaryRank56Sets15
import BinaryRank56Sets16
import BinaryRank56Sets19
import BinaryRank56Sets24
import BinaryRank56Sets25
import FermatRank60Context
import FermatRank60Tree000
import FermatRank60Tree009
import FermatRank60Tree066
import FermatRank60Tree067

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank60Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2203 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set214 FermatWindowSuccessorSieve.s925) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2159 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set214 FermatRank56Midwindow.set475) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360131583∈X
  · exact n2160 c (admitChoice h (req 34360131583 hp) (FermatRank56Midwindow.kill34360131583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2203 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2204 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set200 FermatRank56Midwindow.set472) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2158 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set200 FermatRank56Midwindow.set475) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:25288523647∈X
  · exact n2159 c (admitChoice h (req 25288523647 hp) (FermatRank56Midwindow.kill25288523647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2204 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2205 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set176 FermatRank56Midwindow.set473) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2157 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set176 FermatRank56Midwindow.set475) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact n2158 c (admitChoice h (req 17180131327 hp) (FermatRank56Midwindow.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2205 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2206 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set93 FermatRank56Midwindow.set474) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2156 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set93 FermatRank56Midwindow.set475) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:16636960663∈X
  · exact n2157 c (admitChoice h (req 16636960663 hp) (FermatRank56Midwindow.kill16636960663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2206 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2154 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set93 FermatRank56Midwindow.set477) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4295032831∈X
  · exact n2155 c (admitChoice h (req 4295032831 hp) (FermatRank56Midwindow.kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2156 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2207 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set77 FermatRank56Midwindow.set476) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2153 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set77 FermatRank56Midwindow.set477) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:2147483647∈X
  · exact n2154 c (admitChoice h (req 2147483647 hp) (FermatRank56Midwindow.kill2147483647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2207 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2208 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set64 FermatRank56Midwindow.set669) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2152 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set64 FermatRank56Midwindow.set670) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:2079620083∈X
  · exact n2153 c (admitChoice h (req 2079620083 hp) (FermatRank56Midwindow.kill2079620083 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2208 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2209 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set54 FermatRank56Midwindow.set1007) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2151 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set54 FermatRank56Midwindow.set1008) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1108813087∈X
  · exact n2152 c (admitChoice h (req 1108813087 hp) (FermatRank56Midwindow.kill1108813087 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2209 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2210 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set36 FermatRank56Midwindow.set996) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2150 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set36 FermatRank56Midwindow.set1008) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1073758207∈X
  · exact n2151 c (admitChoice h (req 1073758207 hp) (FermatRank56Midwindow.kill1073758207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2210 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n332 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set36 FermatRank56Midwindow.set1015) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:536866807∈X
  · exact n333 c (admitChoice h (req 536866807 hp) (FermatRank56Midwindow.kill536866807 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2150 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n32 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set36 FermatRank56Midwindow.set1016) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:395133181∈X
  · exact n33 c (admitChoice h (req 395133181 hp) (FermatRank56Midwindow.kill395133181 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n332 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2211 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set21 FermatRank56Midwindow.set1003) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n31 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set21 FermatRank56Midwindow.set1016) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:197566591∈X
  · exact n32 c (admitChoice h (req 197566591 hp) (FermatRank56Midwindow.kill197566591 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2211 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n29 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set21 FermatRank56Midwindow.set1017) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:116917561∈X
  · exact n30 c (admitChoice h (req 116917561 hp) (FermatRank56Midwindow.kill116917561 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n31 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n27 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set21 FermatRank56Midwindow.set1019) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:116916223∈X
  · exact n28 c (admitChoice h (req 116916223 hp) (FermatRank56Midwindow.kill116916223 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n29 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n25 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set21 FermatRank56Midwindow.set1020) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:98783263∈X
  · exact n26 c (admitChoice h (req 98783263 hp) (FermatRank56Midwindow.kill98783263 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n27 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2215 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set38 FermatRank56Midwindow.set674) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2216 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set30 FermatRank56Midwindow.set672) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2214 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set30 FermatRank56Midwindow.set674) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:197566591∈X
  · exact n2215 c (admitChoice h (req 197566591 hp) (FermatRank56Midwindow.kill197566591 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2216 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2219 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set41 FermatRank56Midwindow.set617) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2220 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set34 FermatRank56Midwindow.set606) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2218 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set34 FermatRank56Midwindow.set617) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:197566591∈X
  · exact n2219 c (admitChoice h (req 197566591 hp) (FermatRank56Midwindow.kill197566591 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2220 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2221 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set23 FermatRank56Midwindow.set774) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2217 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set23 FermatRank56Midwindow.set775) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:116917561∈X
  · exact n2218 c (admitChoice h (req 116917561 hp) (FermatRank56Midwindow.kill116917561 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2221 c (exclude h req hp (by decide +kernel))

end FermatRank60Midwindow
#print axioms FermatRank60Midwindow.n2217
