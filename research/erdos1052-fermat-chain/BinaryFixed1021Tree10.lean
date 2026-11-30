import BinaryFixed1021Clash0
import BinaryFixed1021Clash1
import BinaryFixed1021Sets0
import BinaryFixed1021Sets1
import BinaryFixed1021Sets2
import BinaryFixed1021Sets3
import BinaryFixed1021Sets4
import BinaryFixed1021Sets5
import BinaryFixed1021Tree02
import BinaryFixed1021Tree09

namespace FermatFixed1021Box
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual FermatFixedPool1021

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node38 {X : Finset ℕ} (c : Context X) (h : Bounds X set21 set430) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 16777183∈X
  · exact node39 c (admitChoice h (req 16777183 hp) (kill16777183 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node40 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node131 {X : Finset ℕ} (c : Context X) (h : Bounds X set18 set429) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node37 {X : Finset ℕ} (c : Context X) (h : Bounds X set18 set430) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 6273031∈X
  · exact node38 c (admitChoice h (req 6273031 hp) (kill6273031 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node131 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node132 {X : Finset ℕ} (c : Context X) (h : Bounds X set9 set427) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node36 {X : Finset ℕ} (c : Context X) (h : Bounds X set9 set431) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 4194271∈X
  · exact node37 c (admitChoice h (req 4194271 hp) (kill4194271 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node132 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node34 {X : Finset ℕ} (c : Context X) (h : Bounds X set9 set432) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 1568257∈X
  · exact node35 c (admitChoice h (req 1568257 hp) (kill1568257 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node36 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node32 {X : Finset ℕ} (c : Context X) (h : Bounds X set9 set433) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 1048573∈X
  · exact node33 c (admitChoice h (req 1048573 hp) (kill1048573 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node34 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node30 {X : Finset ℕ} (c : Context X) (h : Bounds X set9 set435) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 1015423∈X
  · exact node31 c (admitChoice h (req 1015423 hp) (kill1015423 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node32 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node138 {X : Finset ℕ} (c : Context X) (h : Bounds X set22 set420) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node142 {X : Finset ℕ} (c : Context X) (h : Bounds X set31 set292) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node144 {X : Finset ℕ} (c : Context X) (h : Bounds X set34 set287) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node147 {X : Finset ℕ} (c : Context X) (h : Bounds X set39 set372) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))
end FermatFixed1021Box
