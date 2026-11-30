import BinaryRank56Clash05
import BinaryRank56Clash06
import BinaryRank56Context
import BinaryRank56Sets04
import BinaryRank56Sets05
import BinaryRank56Sets06
import BinaryRank56Sets07
import BinaryRank56Sets13
import BinaryRank56Sets21
import BinaryRank56Sets23
import BinaryRank56Sets24
import BinaryRank56Tree007

/-! Finite-window proof at the remaining period 8039. -/
namespace FermatRank56Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n127 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set272 set867) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n128 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set231 set859) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n126 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set231 set872) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 39444906847∈X
  · exact n127 c (admitChoice h (req 39444906847 hp) (kill39444906847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n128 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n116 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set231 set873) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 34360786951∈X
  · exact n117 c (admitChoice h (req 34360786951 hp) (kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n126 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n132 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set290 set534) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n133 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set273 set933) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n131 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set273 set934) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 59860992511∈X
  · exact n132 c (admitChoice h (req 59860992511 hp) (kill59860992511 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n133 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n134 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set245 set959) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n130 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set245 set961) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 39444906847∈X
  · exact n131 c (admitChoice h (req 39444906847 hp) (kill39444906847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n134 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n135 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set184 set960) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n129 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set184 set961) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 34360786951∈X
  · exact n130 c (admitChoice h (req 34360786951 hp) (kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n135 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n115 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set184 set964) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 34360131583∈X
  · exact n116 c (admitChoice h (req 34360131583 hp) (kill34360131583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n129 c (exclude h req hp (by decide +kernel))
end FermatRank56Midwindow
