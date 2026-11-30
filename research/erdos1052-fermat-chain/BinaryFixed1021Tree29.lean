import BinaryFixed1021Clash0
import BinaryFixed1021Clash1
import BinaryFixed1021Sets0
import BinaryFixed1021Sets1
import BinaryFixed1021Sets2
import BinaryFixed1021Sets3
import BinaryFixed1021Sets4
import BinaryFixed1021Sets5
import BinaryFixed1021Tree10
import BinaryFixed1021Tree28

namespace FermatFixed1021Box
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual FermatFixedPool1021

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node136 {X : Finset ℕ} (c : Context X) (h : Bounds X set17 set423) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 4194271∈X
  · exact node137 c (admitChoice h (req 4194271 hp) (kill4194271 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node356 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node357 {X : Finset ℕ} (c : Context X) (h : Bounds X set15 set422) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node135 {X : Finset ℕ} (c : Context X) (h : Bounds X set15 set424) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 3136513∈X
  · exact node136 c (admitChoice h (req 3136513 hp) (kill3136513 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node357 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node358 {X : Finset ℕ} (c : Context X) (h : Bounds X set10 set421) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node134 {X : Finset ℕ} (c : Context X) (h : Bounds X set10 set424) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 1568257∈X
  · exact node135 c (admitChoice h (req 1568257 hp) (kill1568257 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node358 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node359 {X : Finset ℕ} (c : Context X) (h : Bounds X set7 set360) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node133 {X : Finset ℕ} (c : Context X) (h : Bounds X set7 set425) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 1015423∈X
  · exact node134 c (admitChoice h (req 1015423 hp) (kill1015423 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node359 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node29 {X : Finset ℕ} (c : Context X) (h : Bounds X set7 set435) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 524287∈X
  · exact node30 c (admitChoice h (req 524287 hp) (kill524287 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node133 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node360 {X : Finset ℕ} (c : Context X) (h : Bounds X set5 set293) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node28 {X : Finset ℕ} (c : Context X) (h : Bounds X set5 set435) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 262147∈X
  · exact node29 c (admitChoice h (req 262147 hp) (kill262147 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node360 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node361 {X : Finset ℕ} (c : Context X) (h : Bounds X set2 set450) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node27 {X : Finset ℕ} (c : Context X) (h : Bounds X set2 set452) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 155383∈X
  · exact node28 c (admitChoice h (req 155383 hp) (kill155383 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node361 c (exclude h req hp (by decide +kernel))
end FermatFixed1021Box
