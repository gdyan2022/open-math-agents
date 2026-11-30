import BinaryRank56Clash05
import BinaryRank56Clash06
import BinaryRank56Context
import BinaryRank56Sets04
import BinaryRank56Sets05
import BinaryRank56Sets06
import BinaryRank56Sets07
import BinaryRank56Sets13
import BinaryRank56Sets20
import BinaryRank56Sets21
import BinaryRank56Sets23
import BinaryRank56Tree034

/-! Finite-window proof at the remaining period 8039. -/
namespace FermatRank56Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n451 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set284 set537) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n452 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set251 set938) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n450 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set251 set944) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 59860992511∈X
  · exact n451 c (admitChoice h (req 59860992511 hp) (kill59860992511 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n452 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n453 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set199 set943) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n449 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set199 set944) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 34360786951∈X
  · exact n450 c (admitChoice h (req 34360786951 hp) (kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n453 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n441 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set199 set947) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 34360131583∈X
  · exact n442 c (admitChoice h (req 34360131583 hp) (kill34360131583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n449 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n381 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set199 set955) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 25288523647∈X
  · exact n382 c (admitChoice h (req 25288523647 hp) (kill25288523647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n441 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n458 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set288 set531) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n459 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set262 set833) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n457 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set262 set848) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 59860992511∈X
  · exact n458 c (admitChoice h (req 59860992511 hp) (kill59860992511 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n459 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n460 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set234 set845) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n456 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set234 set848) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 34360786951∈X
  · exact n457 c (admitChoice h (req 34360786951 hp) (kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n460 c (exclude h req hp (by decide +kernel))
end FermatRank56Midwindow
