import BinaryRank56Clash02
import BinaryRank56Clash03
import BinaryRank56Context
import BinaryRank56Sets00
import BinaryRank56Sets01
import BinaryRank56Sets16
import BinaryRank56Sets24
import BinaryRank56Sets25
import BinaryRank56Tree001
import BinaryRank56Tree014
import BinaryRank56Tree042
import BinaryRank56Tree043

/-! Finite-window proof at the remaining period 8039. -/
namespace FermatRank56Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n533 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set54 set1008) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 1108813087∈X
  · exact n534 c (admitChoice h (req 1108813087 hp) (kill1108813087 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n547 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n548 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set36 set996) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n532 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set36 set1008) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 1073758207∈X
  · exact n533 c (admitChoice h (req 1073758207 hp) (kill1073758207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n548 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n194 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set36 set1015) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 536866807∈X
  · exact n195 c (admitChoice h (req 536866807 hp) (kill536866807 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n532 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n32 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set36 set1016) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 395133181∈X
  · exact n33 c (admitChoice h (req 395133181 hp) (kill395133181 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n194 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n549 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set21 set1003) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n31 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set21 set1016) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 197566591∈X
  · exact n32 c (admitChoice h (req 197566591 hp) (kill197566591 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n549 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n29 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set21 set1017) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 116917561∈X
  · exact n30 c (admitChoice h (req 116917561 hp) (kill116917561 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n31 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n27 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set21 set1019) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 116916223∈X
  · exact n28 c (admitChoice h (req 116916223 hp) (kill116916223 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n29 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n25 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set21 set1020) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 98783263∈X
  · exact n26 c (admitChoice h (req 98783263 hp) (kill98783263 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n27 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n553 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set38 set674) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n554 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set30 set672) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
end FermatRank56Midwindow
