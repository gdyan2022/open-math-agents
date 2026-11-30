import BinaryFixed1021Clash3
import BinaryFixed1021Clash4
import BinaryFixed1021Sets0
import BinaryFixed1021Sets1
import BinaryFixed1021Sets2
import BinaryFixed1021Sets3
import BinaryFixed1021Sets4
import BinaryFixed1021Sets5
import BinaryFixed1021Tree16
import BinaryFixed1021Tree17

namespace FermatFixed1021Box
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual FermatFixedPool1021

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node227 {X : Finset ℕ} (c : Context X) (h : Bounds X set73 set375) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 17180131327∈X
  · exact node228 c (admitChoice h (req 17180131327 hp) (kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node237 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node225 {X : Finset ℕ} (c : Context X) (h : Bounds X set73 set377) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 7482723967∈X
  · exact node226 c (admitChoice h (req 7482723967 hp) (kill7482723967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node227 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node223 {X : Finset ℕ} (c : Context X) (h : Bounds X set73 set381) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 5091590143∈X
  · exact node224 c (admitChoice h (req 5091590143 hp) (kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node225 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node242 {X : Finset ℕ} (c : Context X) (h : Bounds X set92 set206) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node246 {X : Finset ℕ} (c : Context X) (h : Bounds X set153 set258) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node247 {X : Finset ℕ} (c : Context X) (h : Bounds X set134 set241) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node245 {X : Finset ℕ} (c : Context X) (h : Bounds X set134 set258) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 34360786951∈X
  · exact node246 c (admitChoice h (req 34360786951 hp) (kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node247 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node248 {X : Finset ℕ} (c : Context X) (h : Bounds X set112 set295) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node244 {X : Finset ℕ} (c : Context X) (h : Bounds X set112 set309) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 34360131583∈X
  · exact node245 c (admitChoice h (req 34360131583 hp) (kill34360131583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node248 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node249 {X : Finset ℕ} (c : Context X) (h : Bounds X set81 set307) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node243 {X : Finset ℕ} (c : Context X) (h : Bounds X set81 set309) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 17180131327∈X
  · exact node244 c (admitChoice h (req 17180131327 hp) (kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node249 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node241 {X : Finset ℕ} (c : Context X) (h : Bounds X set81 set310) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 7482723967∈X
  · exact node242 c (admitChoice h (req 7482723967 hp) (kill7482723967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node243 c (exclude h req hp (by decide +kernel))
end FermatFixed1021Box
