import BinaryRank56Clash02
import BinaryRank56Context
import BinaryRank56Sets00
import BinaryRank56Sets01
import BinaryRank56Sets15
import BinaryRank56Sets16
import BinaryRank56Sets19
import BinaryRank56Sets25
import BinaryRank56Tree044

/-! Finite-window proof at the remaining period 8039. -/
namespace FermatRank56Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n552 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set30 set674) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 197566591∈X
  · exact n553 c (admitChoice h (req 197566591 hp) (kill197566591 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n554 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n557 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set41 set617) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n558 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set34 set606) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n556 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set34 set617) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 197566591∈X
  · exact n557 c (admitChoice h (req 197566591 hp) (kill197566591 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n558 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n559 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set23 set774) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n555 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set23 set775) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 116917561∈X
  · exact n556 c (admitChoice h (req 116917561 hp) (kill116917561 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n559 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n551 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set23 set779) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 116916223∈X
  · exact n552 c (admitChoice h (req 116916223 hp) (kill116916223 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n555 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n561 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set26 set675) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n562 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set15 set1018) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n560 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set15 set1022) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 116916223∈X
  · exact n561 c (admitChoice h (req 116916223 hp) (kill116916223 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n562 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n550 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set15 set1023) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 98783263∈X
  · exact n551 c (admitChoice h (req 98783263 hp) (kill98783263 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n560 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n24 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set15 set1024) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 67108351∈X
  · exact n25 c (admitChoice h (req 67108351 hp) (kill67108351 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n550 c (exclude h req hp (by decide +kernel))
end FermatRank56Midwindow
