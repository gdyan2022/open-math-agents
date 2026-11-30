import BinaryFixed1021Clash2
import BinaryFixed1021Clash3
import BinaryFixed1021Sets0
import BinaryFixed1021Sets1
import BinaryFixed1021Sets2
import BinaryFixed1021Sets3
import BinaryFixed1021Sets4
import BinaryFixed1021Sets5
import BinaryFixed1021Tree19
import BinaryFixed1021Tree21
import BinaryFixed1021Tree22

namespace FermatFixed1021Box
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual FermatFixedPool1021

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node281 {X : Finset ℕ} (c : Context X) (h : Bounds X set76 set391) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 5091590143∈X
  · exact node282 c (admitChoice h (req 5091590143 hp) (kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node297 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node298 {X : Finset ℕ} (c : Context X) (h : Bounds X set63 set388) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node280 {X : Finset ℕ} (c : Context X) (h : Bounds X set63 set391) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 4295032831∈X
  · exact node281 c (admitChoice h (req 4295032831 hp) (kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node298 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node299 {X : Finset ℕ} (c : Context X) (h : Bounds X set52 set389) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node279 {X : Finset ℕ} (c : Context X) (h : Bounds X set52 set391) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 2147483647∈X
  · exact node280 c (admitChoice h (req 2147483647 hp) (kill2147483647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node299 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node300 {X : Finset ℕ} (c : Context X) (h : Bounds X set38 set380) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node278 {X : Finset ℕ} (c : Context X) (h : Bounds X set38 set391) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 1605896191∈X
  · exact node279 c (admitChoice h (req 1605896191 hp) (kill1605896191 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node300 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node252 {X : Finset ℕ} (c : Context X) (h : Bounds X set38 set393) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 1108813087∈X
  · exact node253 c (admitChoice h (req 1108813087 hp) (kill1108813087 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node278 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node174 {X : Finset ℕ} (c : Context X) (h : Bounds X set38 set394) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 1073758207∈X
  · exact node175 c (admitChoice h (req 1073758207 hp) (kill1073758207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node252 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node305 {X : Finset ℕ} (c : Context X) (h : Bounds X set67 set272) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node307 {X : Finset ℕ} (c : Context X) (h : Bounds X set72 set270) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node312 {X : Finset ℕ} (c : Context X) (h : Bounds X set155 set233) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))
end FermatFixed1021Box
