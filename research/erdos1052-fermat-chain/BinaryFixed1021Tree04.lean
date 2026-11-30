import BinaryFixed1021Clash4
import BinaryFixed1021Clash5
import BinaryFixed1021Sets0
import BinaryFixed1021Sets1
import BinaryFixed1021Sets2
import BinaryFixed1021Sets3
import BinaryFixed1021Sets4
import BinaryFixed1021Sets5
import BinaryFixed1021Tree03

namespace FermatFixed1021Box
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual FermatFixedPool1021

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node77 {X : Finset ℕ} (c : Context X) (h : Bounds X set160 set224) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 325865498407∈X
  · exact node78 c (admitChoice h (req 325865498407 hp) (kill325865498407 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node79 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node75 {X : Finset ℕ} (c : Context X) (h : Bounds X set160 set225) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 205554679807∈X
  · exact node76 c (admitChoice h (req 205554679807 hp) (kill205554679807 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node77 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node81 {X : Finset ℕ} (c : Context X) (h : Bounds X set163 set184) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node83 {X : Finset ℕ} (c : Context X) (h : Bounds X set166 set226) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node84 {X : Finset ℕ} (c : Context X) (h : Bounds X set68 set298) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node82 {X : Finset ℕ} (c : Context X) (h : Bounds X set68 set300) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 179057396863∈X
  · exact node83 c (admitChoice h (req 179057396863 hp) (kill179057396863 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node84 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node80 {X : Finset ℕ} (c : Context X) (h : Bounds X set68 set301) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 119723583487∈X
  · exact node81 c (admitChoice h (req 119723583487 hp) (kill119723583487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node82 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node74 {X : Finset ℕ} (c : Context X) (h : Bounds X set68 set302) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 59860992511∈X
  · exact node75 c (admitChoice h (req 59860992511 hp) (kill59860992511 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node80 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node72 {X : Finset ℕ} (c : Context X) (h : Bounds X set68 set337) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 39444906847∈X
  · exact node73 c (admitChoice h (req 39444906847 hp) (kill39444906847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node74 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node70 {X : Finset ℕ} (c : Context X) (h : Bounds X set68 set338) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 34360786951∈X
  · exact node71 c (admitChoice h (req 34360786951 hp) (kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node72 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node68 {X : Finset ℕ} (c : Context X) (h : Bounds X set68 set341) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 34360131583∈X
  · exact node69 c (admitChoice h (req 34360131583 hp) (kill34360131583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node70 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node66 {X : Finset ℕ} (c : Context X) (h : Bounds X set68 set342) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 33273350167∈X
  · exact node67 c (admitChoice h (req 33273350167 hp) (kill33273350167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node68 c (exclude h req hp (by decide +kernel))
end FermatFixed1021Box
