import BinaryFixed8039Clash2
import BinaryFixed8039Clash3
import BinaryFixed8039Sets0
import BinaryFixed8039Sets1
import BinaryFixed8039Sets2
import BinaryFixed8039Sets3
import BinaryFixed8039Sets4
import BinaryFixed8039Sets5
import BinaryFixed8039Tree14

namespace FermatFixed8039Box
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual FermatFixedPool8039Large

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node203 {X : Finset ℕ} (c : Context X) (h : Bounds X set81 set283) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node204 {X : Finset ℕ} (c : Context X) (h : Bounds X set61 set282) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node202 {X : Finset ℕ} (c : Context X) (h : Bounds X set61 set283) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 4295032831∈X
  · exact node203 c (admitChoice h (req 4295032831 hp) (kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node204 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node200 {X : Finset ℕ} (c : Context X) (h : Bounds X set61 set284) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 2147483647∈X
  · exact node201 c (admitChoice h (req 2147483647 hp) (kill2147483647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node202 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node198 {X : Finset ℕ} (c : Context X) (h : Bounds X set61 set285) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 2079620083∈X
  · exact node199 c (admitChoice h (req 2079620083 hp) (kill2079620083 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node200 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node208 {X : Finset ℕ} (c : Context X) (h : Bounds X set84 set307) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node210 {X : Finset ℕ} (c : Context X) (h : Bounds X set89 set298) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node213 {X : Finset ℕ} (c : Context X) (h : Bounds X set106 set225) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node215 {X : Finset ℕ} (c : Context X) (h : Bounds X set113 set224) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node217 {X : Finset ℕ} (c : Context X) (h : Bounds X set119 set223) : goalBox X := by
  exact c.fail set119 h.lower 2817689240329720807004713298529984118297124657724709791710297810857361408 1408844620184510995595858188686189290607743605530027453473377764345845941 30 246 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node218 {X : Finset ℕ} (c : Context X) (h : Bounds X set95 set222) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node216 {X : Finset ℕ} (c : Context X) (h : Bounds X set95 set223) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 25288523647∈X
  · exact node217 c (admitChoice h (req 25288523647 hp) (kill25288523647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node218 c (exclude h req hp (by decide +kernel))
end FermatFixed8039Box
