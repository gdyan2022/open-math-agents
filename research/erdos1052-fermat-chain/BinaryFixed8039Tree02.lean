import BinaryFixed8039Clash3
import BinaryFixed8039Clash4
import BinaryFixed8039Sets0
import BinaryFixed8039Sets1
import BinaryFixed8039Sets2
import BinaryFixed8039Sets3
import BinaryFixed8039Sets4
import BinaryFixed8039Sets5
import BinaryFixed8039Tree01

namespace FermatFixed8039Box
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual FermatFixedPool8039Large

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node52 {X : Finset ℕ} (c : Context X) (h : Bounds X set128 set191) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node54 {X : Finset ℕ} (c : Context X) (h : Bounds X set143 set200) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node56 {X : Finset ℕ} (c : Context X) (h : Bounds X set151 set193) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node57 {X : Finset ℕ} (c : Context X) (h : Bounds X set96 set197) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node55 {X : Finset ℕ} (c : Context X) (h : Bounds X set96 set198) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 39444906847∈X
  · exact node56 c (admitChoice h (req 39444906847 hp) (kill39444906847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node57 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node53 {X : Finset ℕ} (c : Context X) (h : Bounds X set96 set200) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 34360786951∈X
  · exact node54 c (admitChoice h (req 34360786951 hp) (kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node55 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node51 {X : Finset ℕ} (c : Context X) (h : Bounds X set96 set202) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 33273350167∈X
  · exact node52 c (admitChoice h (req 33273350167 hp) (kill33273350167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node53 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node49 {X : Finset ℕ} (c : Context X) (h : Bounds X set96 set204) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 17180131327∈X
  · exact node50 c (admitChoice h (req 17180131327 hp) (kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node51 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node61 {X : Finset ℕ} (c : Context X) (h : Bounds X set140 set268) : goalBox X := by
  exact c.fail set140 h.lower 11006598595037971902362161322382750462098143194237147623868350823661568 5503299297694017863765687814234200121838032857681009838179021560551457 30 238 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node62 {X : Finset ℕ} (c : Context X) (h : Bounds X set130 set214) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node60 {X : Finset ℕ} (c : Context X) (h : Bounds X set130 set272) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 34360131583∈X
  · exact node61 c (admitChoice h (req 34360131583 hp) (kill34360131583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node62 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node65 {X : Finset ℕ} (c : Context X) (h : Bounds X set150 set322) : goalBox X := by
  exact c.fail set150 h.lower 47274423673785284610903546343081034703491731151496422958489179093428607324782592 23637211837666903882329666265334261609759739935118951400217002991735861501417491 30 270 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end FermatFixed8039Box
