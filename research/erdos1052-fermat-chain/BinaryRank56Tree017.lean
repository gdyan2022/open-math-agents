import BinaryRank56Clash05
import BinaryRank56Clash06
import BinaryRank56Context
import BinaryRank56Sets04
import BinaryRank56Sets05
import BinaryRank56Sets06
import BinaryRank56Sets07
import BinaryRank56Sets11
import BinaryRank56Sets16
import BinaryRank56Sets18

/-! Finite-window proof at the remaining period 8039. -/
namespace FermatRank56Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n231 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set210 set754) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n233 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set223 set677) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n235 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set248 set749) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n237 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set270 set465) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n238 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set192 set739) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n236 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set192 set746) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 39444906847∈X
  · exact n237 c (admitChoice h (req 39444906847 hp) (kill39444906847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n238 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n234 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set192 set749) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 34360786951∈X
  · exact n235 c (admitChoice h (req 34360786951 hp) (kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n236 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n232 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set192 set752) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 33273350167∈X
  · exact n233 c (admitChoice h (req 33273350167 hp) (kill33273350167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n234 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n230 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set192 set754) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 25288523647∈X
  · exact n231 c (admitChoice h (req 25288523647 hp) (kill25288523647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n232 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n241 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set226 set678) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n244 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set275 set467) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n246 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set314 set736) : False := by
  exact upper_fail h c.high (by decide +kernel)
end FermatRank56Midwindow
