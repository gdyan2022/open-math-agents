import BinaryFixed1021Clash3
import BinaryFixed1021Clash5
import BinaryFixed1021Sets0
import BinaryFixed1021Sets1
import BinaryFixed1021Sets2
import BinaryFixed1021Sets3
import BinaryFixed1021Sets4
import BinaryFixed1021Sets5
import BinaryFixed1021Tree13

namespace FermatFixed1021Box
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual FermatFixedPool1021

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node185 {X : Finset ℕ} (c : Context X) (h : Bounds X set88 set286) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 12847169527∈X
  · exact node186 c (admitChoice h (req 12847169527 hp) (kill12847169527 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node187 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node195 {X : Finset ℕ} (c : Context X) (h : Bounds X set135 set291) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node197 {X : Finset ℕ} (c : Context X) (h : Bounds X set147 set371) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node199 {X : Finset ℕ} (c : Context X) (h : Bounds X set165 set282) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node205 {X : Finset ℕ} (c : Context X) (h : Bounds X set180 set204) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node206 {X : Finset ℕ} (c : Context X) (h : Bounds X set178 set193) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node204 {X : Finset ℕ} (c : Context X) (h : Bounds X set178 set204) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 10427695949023∈X
  · exact node205 c (admitChoice h (req 10427695949023 hp) (kill10427695949023 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node206 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node209 {X : Finset ℕ} (c : Context X) (h : Bounds X set181 set209) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node210 {X : Finset ℕ} (c : Context X) (h : Bounds X set179 set211) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node208 {X : Finset ℕ} (c : Context X) (h : Bounds X set179 set214) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 14839926038527∈X
  · exact node209 c (admitChoice h (req 14839926038527 hp) (kill14839926038527 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node210 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node211 {X : Finset ℕ} (c : Context X) (h : Bounds X set175 set212) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node207 {X : Finset ℕ} (c : Context X) (h : Bounds X set175 set214) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 10427695949023∈X
  · exact node208 c (admitChoice h (req 10427695949023 hp) (kill10427695949023 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node211 c (exclude h req hp (by decide +kernel))
end FermatFixed1021Box
