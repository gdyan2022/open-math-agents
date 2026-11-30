import BinaryFixed1021Clash2
import BinaryFixed1021Sets0
import BinaryFixed1021Sets1
import BinaryFixed1021Sets2
import BinaryFixed1021Sets3
import BinaryFixed1021Sets4
import BinaryFixed1021Sets5

namespace FermatFixed1021Box
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual FermatFixedPool1021

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node2 {X : Finset ℕ} (c : Context X) (h : Bounds X set3 set451) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node4 {X : Finset ℕ} (c : Context X) (h : Bounds X set4 set426) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node7 {X : Finset ℕ} (c : Context X) (h : Bounds X set8 set447) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node10 {X : Finset ℕ} (c : Context X) (h : Bounds X set16 set445) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node12 {X : Finset ℕ} (c : Context X) (h : Bounds X set20 set444) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node14 {X : Finset ℕ} (c : Context X) (h : Bounds X set24 set244) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node16 {X : Finset ℕ} (c : Context X) (h : Bounds X set28 set437) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node18 {X : Finset ℕ} (c : Context X) (h : Bounds X set29 set294) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node20 {X : Finset ℕ} (c : Context X) (h : Bounds X set32 set219) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node22 {X : Finset ℕ} (c : Context X) (h : Bounds X set36 set243) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node23 {X : Finset ℕ} (c : Context X) (h : Bounds X set13 set438) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node21 {X : Finset ℕ} (c : Context X) (h : Bounds X set13 set439) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 554410111∈X
  · exact node22 c (admitChoice h (req 554410111 hp) (kill554410111 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node23 c (exclude h req hp (by decide +kernel))
end FermatFixed1021Box
