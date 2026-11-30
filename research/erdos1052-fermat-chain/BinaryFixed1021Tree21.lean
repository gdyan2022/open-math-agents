import BinaryFixed1021Clash2
import BinaryFixed1021Clash3
import BinaryFixed1021Clash4
import BinaryFixed1021Sets0
import BinaryFixed1021Sets1
import BinaryFixed1021Sets2
import BinaryFixed1021Sets3
import BinaryFixed1021Sets4
import BinaryFixed1021Sets5
import BinaryFixed1021Tree20

namespace FermatFixed1021Box
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual FermatFixedPool1021

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node270 {X : Finset ℕ} (c : Context X) (h : Bounds X set109 set250) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 34360131583∈X
  · exact node271 c (admitChoice h (req 34360131583 hp) (kill34360131583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node274 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node275 {X : Finset ℕ} (c : Context X) (h : Bounds X set74 set245) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node269 {X : Finset ℕ} (c : Context X) (h : Bounds X set74 set250) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 17180131327∈X
  · exact node270 c (admitChoice h (req 17180131327 hp) (kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node275 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node276 {X : Finset ℕ} (c : Context X) (h : Bounds X set61 set248) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node268 {X : Finset ℕ} (c : Context X) (h : Bounds X set61 set250) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 4295032831∈X
  · exact node269 c (admitChoice h (req 4295032831 hp) (kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node276 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node277 {X : Finset ℕ} (c : Context X) (h : Bounds X set47 set249) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node267 {X : Finset ℕ} (c : Context X) (h : Bounds X set47 set250) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 2147483647∈X
  · exact node268 c (admitChoice h (req 2147483647 hp) (kill2147483647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node277 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node253 {X : Finset ℕ} (c : Context X) (h : Bounds X set47 set253) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 1605896191∈X
  · exact node254 c (admitChoice h (req 1605896191 hp) (kill1605896191 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node267 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node284 {X : Finset ℕ} (c : Context X) (h : Bounds X set105 set208) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node286 {X : Finset ℕ} (c : Context X) (h : Bounds X set116 set207) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node287 {X : Finset ℕ} (c : Context X) (h : Bounds X set93 set205) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node285 {X : Finset ℕ} (c : Context X) (h : Bounds X set93 set207) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 17180131327∈X
  · exact node286 c (admitChoice h (req 17180131327 hp) (kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node287 c (exclude h req hp (by decide +kernel))
end FermatFixed1021Box
