import BinaryFixed1021Clash2
import BinaryFixed1021Clash3
import BinaryFixed1021Clash4
import BinaryFixed1021Sets0
import BinaryFixed1021Sets1
import BinaryFixed1021Sets2
import BinaryFixed1021Sets3
import BinaryFixed1021Sets4
import BinaryFixed1021Sets5
import BinaryFixed1021Tree13
import BinaryFixed1021Tree16
import BinaryFixed1021Tree18

namespace FermatFixed1021Box
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual FermatFixedPool1021

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node250 {X : Finset ℕ} (c : Context X) (h : Bounds X set60 set376) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node240 {X : Finset ℕ} (c : Context X) (h : Bounds X set60 set378) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 5091590143∈X
  · exact node241 c (admitChoice h (req 5091590143 hp) (kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node250 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node222 {X : Finset ℕ} (c : Context X) (h : Bounds X set60 set381) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 4295032831∈X
  · exact node223 c (admitChoice h (req 4295032831 hp) (kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node240 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node251 {X : Finset ℕ} (c : Context X) (h : Bounds X set43 set379) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node221 {X : Finset ℕ} (c : Context X) (h : Bounds X set43 set381) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 2147483647∈X
  · exact node222 c (admitChoice h (req 2147483647 hp) (kill2147483647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node251 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node177 {X : Finset ℕ} (c : Context X) (h : Bounds X set43 set392) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 1605896191∈X
  · exact node178 c (admitChoice h (req 1605896191 hp) (kill1605896191 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node221 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node175 {X : Finset ℕ} (c : Context X) (h : Bounds X set43 set394) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 1108813087∈X
  · exact node176 c (admitChoice h (req 1108813087 hp) (kill1108813087 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node177 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node255 {X : Finset ℕ} (c : Context X) (h : Bounds X set66 set253) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node257 {X : Finset ℕ} (c : Context X) (h : Bounds X set71 set252) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node262 {X : Finset ℕ} (c : Context X) (h : Bounds X set154 set240) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node263 {X : Finset ℕ} (c : Context X) (h : Bounds X set136 set238) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node261 {X : Finset ℕ} (c : Context X) (h : Bounds X set136 set240) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 34360786951∈X
  · exact node262 c (admitChoice h (req 34360786951 hp) (kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node263 c (exclude h req hp (by decide +kernel))
end FermatFixed1021Box
