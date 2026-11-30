import BinaryRank56Clash05
import BinaryRank56Context
import BinaryRank56Sets03
import BinaryRank56Sets04
import BinaryRank56Sets05
import BinaryRank56Sets06
import BinaryRank56Sets10
import BinaryRank56Sets13
import BinaryRank56Sets23
import BinaryRank56Tree040

/-! Finite-window proof at the remaining period 8039. -/
namespace FermatRank56Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n521 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set212 set520) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n519 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set212 set522) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 34360786951∈X
  · exact n520 c (admitChoice h (req 34360786951 hp) (kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n521 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n517 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set212 set526) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 33273350167∈X
  · exact n518 c (admitChoice h (req 33273350167 hp) (kill33273350167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n519 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n524 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set258 set409) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n525 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set225 set408) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n523 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set225 set409) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 34360786951∈X
  · exact n524 c (admitChoice h (req 34360786951 hp) (kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n525 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n526 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set197 set521) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n522 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set197 set523) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 33273350167∈X
  · exact n523 c (admitChoice h (req 33273350167 hp) (kill33273350167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n526 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n516 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set197 set526) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 25288523647∈X
  · exact n517 c (admitChoice h (req 25288523647 hp) (kill25288523647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n522 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n527 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set167 set524) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n515 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set167 set526) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 17180131327∈X
  · exact n516 c (admitChoice h (req 17180131327 hp) (kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n527 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n528 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set156 set923) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
end FermatRank56Midwindow
