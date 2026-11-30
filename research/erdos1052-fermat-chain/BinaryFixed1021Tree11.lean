import BinaryFixed1021Clash5
import BinaryFixed1021Sets0
import BinaryFixed1021Sets1
import BinaryFixed1021Sets2
import BinaryFixed1021Sets3
import BinaryFixed1021Sets4
import BinaryFixed1021Sets5

namespace FermatFixed1021Box
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual FermatFixedPool1021

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node149 {X : Finset ℕ} (c : Context X) (h : Bounds X set42 set404) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node151 {X : Finset ℕ} (c : Context X) (h : Bounds X set46 set260) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node153 {X : Finset ℕ} (c : Context X) (h : Bounds X set51 set402) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node155 {X : Finset ℕ} (c : Context X) (h : Bounds X set59 set401) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node157 {X : Finset ℕ} (c : Context X) (h : Bounds X set69 set400) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node159 {X : Finset ℕ} (c : Context X) (h : Bounds X set79 set319) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node162 {X : Finset ℕ} (c : Context X) (h : Bounds X set114 set279) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node164 {X : Finset ℕ} (c : Context X) (h : Bounds X set143 set278) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node168 {X : Finset ℕ} (c : Context X) (h : Bounds X set176 set277) : goalBox X := by
  exact ⟨(show FermatFixed1021Second.common⊆set176 by decide +kernel).trans h.lower,h.upper.trans (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node169 {X : Finset ℕ} (c : Context X) (h : Bounds X set174 set275) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node167 {X : Finset ℕ} (c : Context X) (h : Bounds X set174 set277) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 4918866309127∈X
  · exact node168 c (admitChoice h (req 4918866309127 hp) (kill4918866309127 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node169 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node170 {X : Finset ℕ} (c : Context X) (h : Bounds X set172 set276) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
end FermatFixed1021Box
