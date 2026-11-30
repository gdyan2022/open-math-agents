import BinaryFixed1021Clash0
import BinaryFixed1021Sets0
import BinaryFixed1021Sets1
import BinaryFixed1021Sets2
import BinaryFixed1021Sets3
import BinaryFixed1021Sets4
import BinaryFixed1021Sets5
import BinaryFixed1021Tree02
import BinaryFixed1021Tree29

namespace FermatFixed1021Box
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual FermatFixedPool1021

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node362 {X : Finset ℕ} (c : Context X) (h : Bounds X set0 set449) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node26 {X : Finset ℕ} (c : Context X) (h : Bounds X set0 set452) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 131071∈X
  · exact node27 c (admitChoice h (req 131071 hp) (kill131071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node362 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node0 {X : Finset ℕ} (c : Context X) (h : Bounds X set0 set453) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 63463∈X
  · exact node1 c (admitChoice h (req 63463 hp) (kill63463 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node26 c (exclude h req hp (by decide +kernel))
end FermatFixed1021Box
