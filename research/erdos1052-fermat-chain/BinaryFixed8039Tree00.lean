import BinaryFixed8039Clash0
import BinaryFixed8039Sets0
import BinaryFixed8039Sets1
import BinaryFixed8039Sets2
import BinaryFixed8039Sets3
import BinaryFixed8039Sets4
import BinaryFixed8039Sets5

namespace FermatFixed8039Box
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual FermatFixedPool8039Large

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node2 {X : Finset ℕ} (c : Context X) (h : Bounds X set3 set440) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node4 {X : Finset ℕ} (c : Context X) (h : Bounds X set4 set426) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node7 {X : Finset ℕ} (c : Context X) (h : Bounds X set8 set436) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node8 {X : Finset ℕ} (c : Context X) (h : Bounds X set6 set435) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node6 {X : Finset ℕ} (c : Context X) (h : Bounds X set6 set436) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 524287∈X
  · exact node7 c (admitChoice h (req 524287 hp) (kill524287 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node8 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node9 {X : Finset ℕ} (c : Context X) (h : Bounds X set1 set374) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node5 {X : Finset ℕ} (c : Context X) (h : Bounds X set1 set436) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 262147∈X
  · exact node6 c (admitChoice h (req 262147 hp) (kill262147 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node9 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node3 {X : Finset ℕ} (c : Context X) (h : Bounds X set1 set437) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 155383∈X
  · exact node4 c (admitChoice h (req 155383 hp) (kill155383 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node5 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node1 {X : Finset ℕ} (c : Context X) (h : Bounds X set1 set440) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 131071∈X
  · exact node2 c (admitChoice h (req 131071 hp) (kill131071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node3 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node15 {X : Finset ℕ} (c : Context X) (h : Bounds X set10 set432) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node17 {X : Finset ℕ} (c : Context X) (h : Bounds X set11 set373) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node20 {X : Finset ℕ} (c : Context X) (h : Bounds X set14 set429) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))
end FermatFixed8039Box
