import BinaryFixed1021Clash3
import BinaryFixed1021Clash4
import BinaryFixed1021Sets0
import BinaryFixed1021Sets1
import BinaryFixed1021Sets2
import BinaryFixed1021Sets3
import BinaryFixed1021Sets4
import BinaryFixed1021Sets5
import BinaryFixed1021Tree07

namespace FermatFixed1021Box
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual FermatFixedPool1021

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node124 {X : Finset ℕ} (c : Context X) (h : Bounds X set146 set191) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node120 {X : Finset ℕ} (c : Context X) (h : Bounds X set146 set197) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 39444906847∈X
  · exact node121 c (admitChoice h (req 39444906847 hp) (kill39444906847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node124 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node125 {X : Finset ℕ} (c : Context X) (h : Bounds X set113 set194) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node119 {X : Finset ℕ} (c : Context X) (h : Bounds X set113 set197) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 34360786951∈X
  · exact node120 c (admitChoice h (req 34360786951 hp) (kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node125 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node115 {X : Finset ℕ} (c : Context X) (h : Bounds X set113 set199) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 33273350167∈X
  · exact node116 c (admitChoice h (req 33273350167 hp) (kill33273350167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node119 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node126 {X : Finset ℕ} (c : Context X) (h : Bounds X set86 set198) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node114 {X : Finset ℕ} (c : Context X) (h : Bounds X set86 set199) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 17180131327∈X
  · exact node115 c (admitChoice h (req 17180131327 hp) (kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node126 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node110 {X : Finset ℕ} (c : Context X) (h : Bounds X set86 set200) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 12440990713∈X
  · exact node111 c (admitChoice h (req 12440990713 hp) (kill12440990713 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node114 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node128 {X : Finset ℕ} (c : Context X) (h : Bounds X set95 set332) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node129 {X : Finset ℕ} (c : Context X) (h : Bounds X set26 set343) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node127 {X : Finset ℕ} (c : Context X) (h : Bounds X set26 set345) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 12440990713∈X
  · exact node128 c (admitChoice h (req 12440990713 hp) (kill12440990713 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node129 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node109 {X : Finset ℕ} (c : Context X) (h : Bounds X set26 set347) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 7482723967∈X
  · exact node110 c (admitChoice h (req 7482723967 hp) (kill7482723967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node127 c (exclude h req hp (by decide +kernel))
end FermatFixed1021Box
