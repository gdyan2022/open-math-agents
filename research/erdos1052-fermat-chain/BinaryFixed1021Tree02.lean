import BinaryFixed1021Clash0
import BinaryFixed1021Sets0
import BinaryFixed1021Sets1
import BinaryFixed1021Sets2
import BinaryFixed1021Sets3
import BinaryFixed1021Sets4
import BinaryFixed1021Sets5
import BinaryFixed1021Tree00
import BinaryFixed1021Tree01

namespace FermatFixed1021Box
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual FermatFixedPool1021

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node1 {X : Finset ℕ} (c : Context X) (h : Bounds X set1 set451) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 131071∈X
  · exact node2 c (admitChoice h (req 131071 hp) (kill131071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node3 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node31 {X : Finset ℕ} (c : Context X) (h : Bounds X set11 set434) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node33 {X : Finset ℕ} (c : Context X) (h : Bounds X set12 set361) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node35 {X : Finset ℕ} (c : Context X) (h : Bounds X set14 set432) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node39 {X : Finset ℕ} (c : Context X) (h : Bounds X set25 set428) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node42 {X : Finset ℕ} (c : Context X) (h : Bounds X set30 set262) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node44 {X : Finset ℕ} (c : Context X) (h : Bounds X set33 set210) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node46 {X : Finset ℕ} (c : Context X) (h : Bounds X set37 set339) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node48 {X : Finset ℕ} (c : Context X) (h : Bounds X set40 set355) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node50 {X : Finset ℕ} (c : Context X) (h : Bounds X set44 set261) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node52 {X : Finset ℕ} (c : Context X) (h : Bounds X set50 set353) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node54 {X : Finset ℕ} (c : Context X) (h : Bounds X set57 set334) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))
end FermatFixed1021Box
