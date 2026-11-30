import BinaryFixed1021Clash3
import BinaryFixed1021Clash4
import BinaryFixed1021Sets0
import BinaryFixed1021Sets1
import BinaryFixed1021Sets2
import BinaryFixed1021Sets3
import BinaryFixed1021Sets4
import BinaryFixed1021Sets5
import BinaryFixed1021Tree13
import BinaryFixed1021Tree14
import BinaryFixed1021Tree15

namespace FermatFixed1021Box
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual FermatFixedPool1021

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node218 {X : Finset ℕ} (c : Context X) (h : Bounds X set130 set289) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node219 {X : Finset ℕ} (c : Context X) (h : Bounds X set99 set369) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node217 {X : Finset ℕ} (c : Context X) (h : Bounds X set99 set374) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 34360131583∈X
  · exact node218 c (admitChoice h (req 34360131583 hp) (kill34360131583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node219 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node193 {X : Finset ℕ} (c : Context X) (h : Bounds X set99 set382) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 17180131327∈X
  · exact node194 c (admitChoice h (req 17180131327 hp) (kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node217 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node220 {X : Finset ℕ} (c : Context X) (h : Bounds X set54 set383) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node192 {X : Finset ℕ} (c : Context X) (h : Bounds X set54 set384) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 12847169527∈X
  · exact node193 c (admitChoice h (req 12847169527 hp) (kill12847169527 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node220 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node184 {X : Finset ℕ} (c : Context X) (h : Bounds X set54 set385) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 7482723967∈X
  · exact node185 c (admitChoice h (req 7482723967 hp) (kill7482723967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node192 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node182 {X : Finset ℕ} (c : Context X) (h : Bounds X set54 set387) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 5091590143∈X
  · exact node183 c (admitChoice h (req 5091590143 hp) (kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node184 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node180 {X : Finset ℕ} (c : Context X) (h : Bounds X set54 set390) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 4295032831∈X
  · exact node181 c (admitChoice h (req 4295032831 hp) (kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node182 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node178 {X : Finset ℕ} (c : Context X) (h : Bounds X set54 set392) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 2147483647∈X
  · exact node179 c (admitChoice h (req 2147483647 hp) (kill2147483647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node180 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node224 {X : Finset ℕ} (c : Context X) (h : Bounds X set83 set311) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node226 {X : Finset ℕ} (c : Context X) (h : Bounds X set90 set285) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))
end FermatFixed1021Box
