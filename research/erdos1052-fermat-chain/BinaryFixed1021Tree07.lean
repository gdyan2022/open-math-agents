import BinaryFixed1021Clash3
import BinaryFixed1021Clash4
import BinaryFixed1021Sets0
import BinaryFixed1021Sets1
import BinaryFixed1021Sets2
import BinaryFixed1021Sets3
import BinaryFixed1021Sets4
import BinaryFixed1021Sets5
import BinaryFixed1021Tree05
import BinaryFixed1021Tree06

namespace FermatFixed1021Box
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual FermatFixedPool1021

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node90 {X : Finset ℕ} (c : Context X) (h : Bounds X set78 set328) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 17180131327∈X
  · exact node91 c (admitChoice h (req 17180131327 hp) (kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node92 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node88 {X : Finset ℕ} (c : Context X) (h : Bounds X set78 set329) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 12440990713∈X
  · exact node89 c (admitChoice h (req 12440990713 hp) (kill12440990713 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node90 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node86 {X : Finset ℕ} (c : Context X) (h : Bounds X set78 set330) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 7482723967∈X
  · exact node87 c (admitChoice h (req 7482723967 hp) (kill7482723967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node88 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node112 {X : Finset ℕ} (c : Context X) (h : Bounds X set118 set189) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node113 {X : Finset ℕ} (c : Context X) (h : Bounds X set98 set188) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node111 {X : Finset ℕ} (c : Context X) (h : Bounds X set98 set189) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 17180131327∈X
  · exact node112 c (admitChoice h (req 17180131327 hp) (kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node113 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node117 {X : Finset ℕ} (c : Context X) (h : Bounds X set149 set190) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node118 {X : Finset ℕ} (c : Context X) (h : Bounds X set126 set183) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node116 {X : Finset ℕ} (c : Context X) (h : Bounds X set126 set190) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 34360786951∈X
  · exact node117 c (admitChoice h (req 34360786951 hp) (kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node118 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node122 {X : Finset ℕ} (c : Context X) (h : Bounds X set167 set196) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node123 {X : Finset ℕ} (c : Context X) (h : Bounds X set159 set195) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node121 {X : Finset ℕ} (c : Context X) (h : Bounds X set159 set196) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 205554679807∈X
  · exact node122 c (admitChoice h (req 205554679807 hp) (kill205554679807 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node123 c (exclude h req hp (by decide +kernel))
end FermatFixed1021Box
