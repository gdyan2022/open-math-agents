import BinaryRank56Clash11
import BinaryRank56Clash12
import BinaryRank56Context
import BinaryRank56Sets09
import BinaryRank56Sets11
import BinaryRank56Sets17
import BinaryRank56Sets18
import BinaryRank56Tree018

/-! Finite-window proof at the remaining period 8039. -/
namespace FermatRank56Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n274 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set391 set694) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n276 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set394 set696) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n278 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set397 set446) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n280 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set399 set703) : False := by
  exact c.close set399 set703 h 1219767446077951 31 25989389262867964151025000518906040310955269414668999432664907491348838012258212217614237696 12994694631433995406602802416591213539712966252441766047222641410733076875807280587699304637 [30217748469475898] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n281 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set369 set691) : False := by
  exact c.close set369 set691 h 1219767446077951 32 50760525904038992482470704138488359982334510575525389516923647444040699242691820737527808 25380262952019552906876180328133675033558943481447124011212179274357845353416491215212349 [14332643248950978,21941664197242474,50589466625515804] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n279 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set369 set703) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 828652498124287∈X
  · exact n280 c (admitChoice h (req 828652498124287 hp) (kill828652498124287 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n281 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n277 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set369 set705) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 323137607512171∈X
  · exact n278 c (admitChoice h (req 323137607512171 hp) (kill323137607512171 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n279 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n275 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set369 set707) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 281474439839743∈X
  · exact n276 c (admitChoice h (req 281474439839743 hp) (kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n277 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n273 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set369 set709) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 207163124531071∈X
  · exact n274 c (admitChoice h (req 207163124531071 hp) (kill207163124531071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n275 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n271 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set369 set712) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 200613794127871∈X
  · exact n272 c (admitChoice h (req 200613794127871 hp) (kill200613794127871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n273 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n269 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set369 set715) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 166840907614207∈X
  · exact n270 c (admitChoice h (req 166840907614207 hp) (kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n271 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n267 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set369 set720) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 103581759832063∈X
  · exact n268 c (admitChoice h (req 103581759832063 hp) (kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n269 c (exclude h req hp (by decide +kernel))
end FermatRank56Midwindow
