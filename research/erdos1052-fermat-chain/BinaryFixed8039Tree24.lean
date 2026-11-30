import BinaryFixed8039Clash1
import BinaryFixed8039Sets0
import BinaryFixed8039Sets1
import BinaryFixed8039Sets2
import BinaryFixed8039Sets3
import BinaryFixed8039Sets4
import BinaryFixed8039Sets5
import BinaryFixed8039Tree00
import BinaryFixed8039Tree22
import BinaryFixed8039Tree23

namespace FermatFixed8039Box
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual FermatFixedPool8039Large

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node302 {X : Finset ℕ} (c : Context X) (h : Bounds X set29 set394) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node303 {X : Finset ℕ} (c : Context X) (h : Bounds X set22 set410) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node301 {X : Finset ℕ} (c : Context X) (h : Bounds X set22 set413) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 116916223∈X
  · exact node302 c (admitChoice h (req 116916223 hp) (kill116916223 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node303 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node277 {X : Finset ℕ} (c : Context X) (h : Bounds X set22 set415) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 98783263∈X
  · exact node278 c (admitChoice h (req 98783263 hp) (kill98783263 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node301 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node304 {X : Finset ℕ} (c : Context X) (h : Bounds X set17 set409) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node276 {X : Finset ℕ} (c : Context X) (h : Bounds X set17 set416) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 67108351∈X
  · exact node277 c (admitChoice h (req 67108351 hp) (kill67108351 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node304 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node305 {X : Finset ℕ} (c : Context X) (h : Bounds X set12 set188) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node275 {X : Finset ℕ} (c : Context X) (h : Bounds X set12 set417) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 16777183∈X
  · exact node276 c (admitChoice h (req 16777183 hp) (kill16777183 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node305 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node21 {X : Finset ℕ} (c : Context X) (h : Bounds X set12 set428) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 12347911∈X
  · exact node22 c (admitChoice h (req 12347911 hp) (kill12347911 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node275 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node19 {X : Finset ℕ} (c : Context X) (h : Bounds X set12 set430) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 4194271∈X
  · exact node20 c (admitChoice h (req 4194271 hp) (kill4194271 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node21 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node315 {X : Finset ℕ} (c : Context X) (h : Bounds X set59 set392) : goalBox X := by
  exact c.fail set59 h.lower 7130986093867835729546605983186631367050975545816748693297037312 3565493050730235692752780440446195245559558030690678553065651227 30 218 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node316 {X : Finset ℕ} (c : Context X) (h : Bounds X set52 set391) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
end FermatFixed8039Box
