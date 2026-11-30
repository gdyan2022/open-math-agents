import BinaryRank56Clash05
import BinaryRank56Clash06
import BinaryRank56Clash07
import BinaryRank56Context
import BinaryRank56Sets03
import BinaryRank56Sets05
import BinaryRank56Sets06
import BinaryRank56Sets11
import BinaryRank56Sets16
import BinaryRank56Sets18
import BinaryRank56Sets21
import BinaryRank56Tree017
import BinaryRank56Tree024

/-! Finite-window proof at the remaining period 8039. -/
namespace FermatRank56Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n331 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set271 set464) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n327 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set271 set466) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 404616347647∈X
  · exact n328 c (admitChoice h (req 404616347647 hp) (kill404616347647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n331 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n332 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set204 set740) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n326 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set204 set747) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 39444906847∈X
  · exact n327 c (admitChoice h (req 39444906847 hp) (kill39444906847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n332 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n242 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set204 set750) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 34360786951∈X
  · exact n243 c (admitChoice h (req 34360786951 hp) (kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n326 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n240 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set204 set753) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 33273350167∈X
  · exact n241 c (admitChoice h (req 33273350167 hp) (kill33273350167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n242 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n334 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set219 set676) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n335 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set159 set748) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n333 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set159 set751) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 33273350167∈X
  · exact n334 c (admitChoice h (req 33273350167 hp) (kill33273350167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n335 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n239 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set159 set753) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 25288523647∈X
  · exact n240 c (admitChoice h (req 25288523647 hp) (kill25288523647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n333 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n229 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set159 set754) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 17180131327∈X
  · exact n230 c (admitChoice h (req 17180131327 hp) (kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n239 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n340 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set240 set852) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
end FermatRank56Midwindow
