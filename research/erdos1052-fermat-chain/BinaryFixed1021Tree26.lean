import BinaryFixed1021Clash3
import BinaryFixed1021Clash4
import BinaryFixed1021Sets0
import BinaryFixed1021Sets1
import BinaryFixed1021Sets2
import BinaryFixed1021Sets3
import BinaryFixed1021Sets4
import BinaryFixed1021Sets5
import BinaryFixed1021Tree25

namespace FermatFixed1021Box
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual FermatFixedPool1021

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node337 {X : Finset ℕ} (c : Context X) (h : Bounds X set94 set185) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node335 {X : Finset ℕ} (c : Context X) (h : Bounds X set94 set186) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 17180131327∈X
  · exact node336 c (admitChoice h (req 17180131327 hp) (kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node337 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node333 {X : Finset ℕ} (c : Context X) (h : Bounds X set94 set187) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 12847169527∈X
  · exact node334 c (admitChoice h (req 12847169527 hp) (kill12847169527 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node335 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node342 {X : Finset ℕ} (c : Context X) (h : Bounds X set157 set257) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node343 {X : Finset ℕ} (c : Context X) (h : Bounds X set139 set236) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node341 {X : Finset ℕ} (c : Context X) (h : Bounds X set139 set257) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 34360786951∈X
  · exact node342 c (admitChoice h (req 34360786951 hp) (kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node343 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node344 {X : Finset ℕ} (c : Context X) (h : Bounds X set123 set304) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node340 {X : Finset ℕ} (c : Context X) (h : Bounds X set123 set321) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 34360131583∈X
  · exact node341 c (admitChoice h (req 34360131583 hp) (kill34360131583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node344 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node345 {X : Finset ℕ} (c : Context X) (h : Bounds X set103 set320) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node339 {X : Finset ℕ} (c : Context X) (h : Bounds X set103 set321) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 17180131327∈X
  · exact node340 c (admitChoice h (req 17180131327 hp) (kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node345 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node346 {X : Finset ℕ} (c : Context X) (h : Bounds X set85 set322) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node338 {X : Finset ℕ} (c : Context X) (h : Bounds X set85 set323) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 12847169527∈X
  · exact node339 c (admitChoice h (req 12847169527 hp) (kill12847169527 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node346 c (exclude h req hp (by decide +kernel))
end FermatFixed1021Box
