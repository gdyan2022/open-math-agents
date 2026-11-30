import BinaryFixed1021Clash3
import BinaryFixed1021Clash4
import BinaryFixed1021Sets0
import BinaryFixed1021Sets1
import BinaryFixed1021Sets2
import BinaryFixed1021Sets3
import BinaryFixed1021Sets4
import BinaryFixed1021Sets5
import BinaryFixed1021Tree23

namespace FermatFixed1021Box
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual FermatFixedPool1021

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node313 {X : Finset ℕ} (c : Context X) (h : Bounds X set137 set231) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node311 {X : Finset ℕ} (c : Context X) (h : Bounds X set137 set233) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 34360786951∈X
  · exact node312 c (admitChoice h (req 34360786951 hp) (kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node313 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node314 {X : Finset ℕ} (c : Context X) (h : Bounds X set121 set228) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node310 {X : Finset ℕ} (c : Context X) (h : Bounds X set121 set269) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 34360131583∈X
  · exact node311 c (admitChoice h (req 34360131583 hp) (kill34360131583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node314 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node315 {X : Finset ℕ} (c : Context X) (h : Bounds X set101 set264) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node309 {X : Finset ℕ} (c : Context X) (h : Bounds X set101 set269) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 17180131327∈X
  · exact node310 c (admitChoice h (req 17180131327 hp) (kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node315 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node316 {X : Finset ℕ} (c : Context X) (h : Bounds X set56 set265) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node308 {X : Finset ℕ} (c : Context X) (h : Bounds X set56 set269) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 12847169527∈X
  · exact node309 c (admitChoice h (req 12847169527 hp) (kill12847169527 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node316 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node306 {X : Finset ℕ} (c : Context X) (h : Bounds X set56 set270) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 4295032831∈X
  · exact node307 c (admitChoice h (req 4295032831 hp) (kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node308 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node304 {X : Finset ℕ} (c : Context X) (h : Bounds X set56 set272) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 2147483647∈X
  · exact node305 c (admitChoice h (req 2147483647 hp) (kill2147483647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node306 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node322 {X : Finset ℕ} (c : Context X) (h : Bounds X set152 set232) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node323 {X : Finset ℕ} (c : Context X) (h : Bounds X set133 set230) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
end FermatFixed1021Box
