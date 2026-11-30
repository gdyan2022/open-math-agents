import BinaryFixed8039Clash0
import BinaryFixed8039Sets0
import BinaryFixed8039Sets1
import BinaryFixed8039Sets2
import BinaryFixed8039Sets3
import BinaryFixed8039Sets4
import BinaryFixed8039Sets5
import BinaryFixed8039Tree00
import BinaryFixed8039Tree27

namespace FermatFixed8039Box
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual FermatFixedPool8039Large

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node339 {X : Finset ℕ} (c : Context X) (h : Bounds X set2 set439) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node11 {X : Finset ℕ} (c : Context X) (h : Bounds X set2 set441) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 155383∈X
  · exact node12 c (admitChoice h (req 155383 hp) (kill155383 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node339 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node340 {X : Finset ℕ} (c : Context X) (h : Bounds X set0 set438) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node10 {X : Finset ℕ} (c : Context X) (h : Bounds X set0 set441) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 131071∈X
  · exact node11 c (admitChoice h (req 131071 hp) (kill131071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node340 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node0 {X : Finset ℕ} (c : Context X) (h : Bounds X set0 set442) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 63463∈X
  · exact node1 c (admitChoice h (req 63463 hp) (kill63463 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node10 c (exclude h req hp (by decide +kernel))
end FermatFixed8039Box
