import BinaryRank56Clash05
import BinaryRank56Context
import BinaryRank56Sets04
import BinaryRank56Sets05
import BinaryRank56Sets06
import BinaryRank56Sets07
import BinaryRank56Sets08
import BinaryRank56Sets10
import BinaryRank56Sets13
import BinaryRank56Sets17
import BinaryRank56Sets20
import BinaryRank56Sets21
import BinaryRank56Tree028

/-! Finite-window proof at the remaining period 8039. -/
namespace FermatRank56Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n377 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set205 set684) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n375 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set205 set686) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 34360786951∈X
  · exact n376 c (admitChoice h (req 34360786951 hp) (kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n377 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n378 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set160 set685) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n374 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set160 set686) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 25288523647∈X
  · exact n375 c (admitChoice h (req 25288523647 hp) (kill25288523647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n378 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n372 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set160 set687) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 17180131327∈X
  · exact n373 c (admitChoice h (req 17180131327 hp) (kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n374 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n370 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set160 set688) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 16636960663∈X
  · exact n371 c (admitChoice h (req 16636960663 hp) (kill16636960663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n372 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n384 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set265 set850) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n386 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set282 set529) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n388 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set296 set418) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n390 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set310 set825) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n392 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set323 set824) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n394 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set326 set827) : False := by
  exact upper_fail h c.high (by decide +kernel)
end FermatRank56Midwindow
