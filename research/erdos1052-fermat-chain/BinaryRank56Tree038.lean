import BinaryRank56Clash05
import BinaryRank56Clash07
import BinaryRank56Clash08
import BinaryRank56Context
import BinaryRank56Sets04
import BinaryRank56Sets05
import BinaryRank56Sets06
import BinaryRank56Sets07
import BinaryRank56Sets08
import BinaryRank56Sets11
import BinaryRank56Tree037

/-! Finite-window proof at the remaining period 8039. -/
namespace FermatRank56Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n483 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set244 set458) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 404616347647∈X
  · exact n484 c (admitChoice h (req 404616347647 hp) (kill404616347647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n485 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n486 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set181 set454) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n482 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set181 set458) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 34360786951∈X
  · exact n483 c (admitChoice h (req 34360786951 hp) (kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n486 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n480 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set181 set461) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 25288523647∈X
  · exact n481 c (admitChoice h (req 25288523647 hp) (kill25288523647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n482 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n478 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set181 set463) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 17180131327∈X
  · exact n479 c (admitChoice h (req 17180131327 hp) (kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n480 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n489 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set211 set462) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n493 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set329 set452) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n495 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set333 set450) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n497 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set339 set448) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n498 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set313 set444) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n496 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set313 set448) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 4764716586241∈X
  · exact n497 c (admitChoice h (req 4764716586241 hp) (kill4764716586241 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n498 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n494 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set313 set450) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 4398180729727∈X
  · exact n495 c (admitChoice h (req 4398180729727 hp) (kill4398180729727 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n496 c (exclude h req hp (by decide +kernel))
end FermatRank56Midwindow
