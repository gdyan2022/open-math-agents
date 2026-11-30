import BinaryFixed1021Clash3
import BinaryFixed1021Clash4
import BinaryFixed1021Sets0
import BinaryFixed1021Sets1
import BinaryFixed1021Sets2
import BinaryFixed1021Sets3
import BinaryFixed1021Sets4
import BinaryFixed1021Sets5
import BinaryFixed1021Tree21

namespace FermatFixed1021Box
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual FermatFixedPool1021

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node283 {X : Finset ℕ} (c : Context X) (h : Bounds X set93 set208) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 12847169527∈X
  · exact node284 c (admitChoice h (req 12847169527 hp) (kill12847169527 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node285 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node292 {X : Finset ℕ} (c : Context X) (h : Bounds X set156 set259) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node293 {X : Finset ℕ} (c : Context X) (h : Bounds X set138 set242) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node291 {X : Finset ℕ} (c : Context X) (h : Bounds X set138 set259) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 34360786951∈X
  · exact node292 c (admitChoice h (req 34360786951 hp) (kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node293 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node294 {X : Finset ℕ} (c : Context X) (h : Bounds X set122 set296) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node290 {X : Finset ℕ} (c : Context X) (h : Bounds X set122 set312) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 34360131583∈X
  · exact node291 c (admitChoice h (req 34360131583 hp) (kill34360131583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node294 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node295 {X : Finset ℕ} (c : Context X) (h : Bounds X set102 set308) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node289 {X : Finset ℕ} (c : Context X) (h : Bounds X set102 set312) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 17180131327∈X
  · exact node290 c (admitChoice h (req 17180131327 hp) (kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node295 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node296 {X : Finset ℕ} (c : Context X) (h : Bounds X set84 set313) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node288 {X : Finset ℕ} (c : Context X) (h : Bounds X set84 set314) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 12847169527∈X
  · exact node289 c (admitChoice h (req 12847169527 hp) (kill12847169527 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node296 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node282 {X : Finset ℕ} (c : Context X) (h : Bounds X set84 set316) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 7482723967∈X
  · exact node283 c (admitChoice h (req 7482723967 hp) (kill7482723967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node288 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node297 {X : Finset ℕ} (c : Context X) (h : Bounds X set76 set386) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
end FermatFixed1021Box
