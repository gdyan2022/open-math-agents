import BinaryFixed8039Clash1
import BinaryFixed8039Clash2
import BinaryFixed8039Sets0
import BinaryFixed8039Sets1
import BinaryFixed8039Sets2
import BinaryFixed8039Sets3
import BinaryFixed8039Sets4
import BinaryFixed8039Sets5
import BinaryFixed8039Tree22

namespace FermatFixed8039Box
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual FermatFixedPool8039Large

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node291 {X : Finset ℕ} (c : Context X) (h : Bounds X set31 set399) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node279 {X : Finset ℕ} (c : Context X) (h : Bounds X set31 set402) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 197566591∈X
  · exact node280 c (admitChoice h (req 197566591 hp) (kill197566591 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node291 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node296 {X : Finset ℕ} (c : Context X) (h : Bounds X set51 set385) : goalBox X := by
  exact c.fail set51 h.lower 101335861093552758341803948715654641682400856244224 50667930613011858612510543596058449472443307222097 31 172 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node297 {X : Finset ℕ} (c : Context X) (h : Bounds X set47 set376) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node295 {X : Finset ℕ} (c : Context X) (h : Bounds X set47 set387) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 536866807∈X
  · exact node296 c (admitChoice h (req 536866807 hp) (kill536866807 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node297 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node298 {X : Finset ℕ} (c : Context X) (h : Bounds X set42 set388) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node294 {X : Finset ℕ} (c : Context X) (h : Bounds X set42 set389) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 395133181∈X
  · exact node295 c (admitChoice h (req 395133181 hp) (kill395133181 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node298 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node299 {X : Finset ℕ} (c : Context X) (h : Bounds X set35 set386) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node293 {X : Finset ℕ} (c : Context X) (h : Bounds X set35 set389) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 197566591∈X
  · exact node294 c (admitChoice h (req 197566591 hp) (kill197566591 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node299 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node300 {X : Finset ℕ} (c : Context X) (h : Bounds X set25 set411) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node292 {X : Finset ℕ} (c : Context X) (h : Bounds X set25 set412) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 116917561∈X
  · exact node293 c (admitChoice h (req 116917561 hp) (kill116917561 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node300 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node278 {X : Finset ℕ} (c : Context X) (h : Bounds X set25 set414) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 116916223∈X
  · exact node279 c (admitChoice h (req 116916223 hp) (kill116916223 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node292 c (exclude h req hp (by decide +kernel))
end FermatFixed8039Box
