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
import BinaryRank56Tree035

/-! Finite-window proof at the remaining period 8039. -/
namespace FermatRank56Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n461 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set206 set949) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n455 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set206 set953) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 34360131583∈X
  · exact n456 c (admitChoice h (req 34360131583 hp) (kill34360131583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n461 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n462 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set175 set945) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n454 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set175 set953) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 25288523647∈X
  · exact n455 c (admitChoice h (req 25288523647 hp) (kill25288523647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n462 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n380 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set175 set955) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 17180131327∈X
  · exact n381 c (admitChoice h (req 17180131327 hp) (kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n454 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n468 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set289 set532) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n469 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set264 set834) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n467 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set264 set849) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 59860992511∈X
  · exact n468 c (admitChoice h (req 59860992511 hp) (kill59860992511 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n469 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n470 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set236 set846) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n466 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set236 set849) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 34360786951∈X
  · exact n467 c (admitChoice h (req 34360786951 hp) (kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n470 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n471 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set209 set950) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n465 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set209 set954) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 34360131583∈X
  · exact n466 c (admitChoice h (req 34360131583 hp) (kill34360131583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n471 c (exclude h req hp (by decide +kernel))
end FermatRank56Midwindow
