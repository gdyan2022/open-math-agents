import BinaryRank56Clash05
import BinaryRank56Clash06
import BinaryRank56Context
import BinaryRank56Sets04
import BinaryRank56Sets05
import BinaryRank56Sets06
import BinaryRank56Sets07
import BinaryRank56Sets08
import BinaryRank56Sets10
import BinaryRank56Sets11
import BinaryRank56Sets17
import BinaryRank56Sets18
import BinaryRank56Sets19
import BinaryRank56Tree001

/-! Finite-window proof at the remaining period 8039. -/
namespace FermatRank56Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n52 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set220 set681) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n54 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set243 set759) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n56 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set267 set470) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n57 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set161 set755) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n55 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set161 set757) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 39444906847∈X
  · exact n56 c (admitChoice h (req 39444906847 hp) (kill39444906847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n57 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n53 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set161 set759) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 34360786951∈X
  · exact n54 c (admitChoice h (req 34360786951 hp) (kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n55 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n51 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set161 set761) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 33273350167∈X
  · exact n52 c (admitChoice h (req 33273350167 hp) (kill33273350167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n53 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n49 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set161 set763) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 17180131327∈X
  · exact n50 c (admitChoice h (req 17180131327 hp) (kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n51 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n63 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set300 set442) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n66 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set321 set438) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n68 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set322 set785) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n71 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set335 set783) : False := by
  exact upper_fail h c.high (by decide +kernel)
end FermatRank56Midwindow
