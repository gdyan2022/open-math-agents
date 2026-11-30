import BinaryFixed1021Clash3
import BinaryFixed1021Clash4
import BinaryFixed1021Sets0
import BinaryFixed1021Sets1
import BinaryFixed1021Sets2
import BinaryFixed1021Sets3
import BinaryFixed1021Sets4
import BinaryFixed1021Sets5
import BinaryFixed1021Tree03
import BinaryFixed1021Tree04

namespace FermatFixed1021Box
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual FermatFixedPool1021

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node64 {X : Finset ℕ} (c : Context X) (h : Bounds X set68 set344) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 17180131327∈X
  · exact node65 c (admitChoice h (req 17180131327 hp) (kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node66 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node62 {X : Finset ℕ} (c : Context X) (h : Bounds X set68 set346) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 12440990713∈X
  · exact node63 c (admitChoice h (req 12440990713 hp) (kill12440990713 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node64 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node60 {X : Finset ℕ} (c : Context X) (h : Bounds X set68 set348) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 7482723967∈X
  · exact node61 c (admitChoice h (req 7482723967 hp) (kill7482723967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node62 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node58 {X : Finset ℕ} (c : Context X) (h : Bounds X set68 set350) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 5091590143∈X
  · exact node59 c (admitChoice h (req 5091590143 hp) (kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node60 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node87 {X : Finset ℕ} (c : Context X) (h : Bounds X set91 set192) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node89 {X : Finset ℕ} (c : Context X) (h : Bounds X set97 set327) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node91 {X : Finset ℕ} (c : Context X) (h : Bounds X set111 set328) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node94 {X : Finset ℕ} (c : Context X) (h : Bounds X set140 set255) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node96 {X : Finset ℕ} (c : Context X) (h : Bounds X set148 set303) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node97 {X : Finset ℕ} (c : Context X) (h : Bounds X set125 set297) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node95 {X : Finset ℕ} (c : Context X) (h : Bounds X set125 set303) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 34360786951∈X
  · exact node96 c (admitChoice h (req 34360786951 hp) (kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node97 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node93 {X : Finset ℕ} (c : Context X) (h : Bounds X set125 set317) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 34360131583∈X
  · exact node94 c (admitChoice h (req 34360131583 hp) (kill34360131583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node95 c (exclude h req hp (by decide +kernel))
end FermatFixed1021Box
