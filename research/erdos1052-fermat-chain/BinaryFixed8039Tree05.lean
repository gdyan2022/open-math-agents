import BinaryFixed8039Clash4
import BinaryFixed8039Sets0
import BinaryFixed8039Sets1
import BinaryFixed8039Sets2
import BinaryFixed8039Sets3
import BinaryFixed8039Sets4
import BinaryFixed8039Sets5
import BinaryFixed8039Tree04

namespace FermatFixed8039Box
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual FermatFixedPool8039Large

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node92 {X : Finset ℕ} (c : Context X) (h : Bounds X set126 set206) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node90 {X : Finset ℕ} (c : Context X) (h : Bounds X set126 set207) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 119723583487∈X
  · exact node91 c (admitChoice h (req 119723583487 hp) (kill119723583487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node92 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node88 {X : Finset ℕ} (c : Context X) (h : Bounds X set126 set208) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 88114671487∈X
  · exact node89 c (admitChoice h (req 88114671487 hp) (kill88114671487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node90 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node86 {X : Finset ℕ} (c : Context X) (h : Bounds X set126 set213) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 34360786951∈X
  · exact node87 c (admitChoice h (req 34360786951 hp) (kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node88 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node84 {X : Finset ℕ} (c : Context X) (h : Bounds X set126 set270) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 34360131583∈X
  · exact node85 c (admitChoice h (req 34360131583 hp) (kill34360131583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node86 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node95 {X : Finset ℕ} (c : Context X) (h : Bounds X set149 set269) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node97 {X : Finset ℕ} (c : Context X) (h : Bounds X set158 set253) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node99 {X : Finset ℕ} (c : Context X) (h : Bounds X set162 set181) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node101 {X : Finset ℕ} (c : Context X) (h : Bounds X set168 set180) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node102 {X : Finset ℕ} (c : Context X) (h : Bounds X set136 set254) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node100 {X : Finset ℕ} (c : Context X) (h : Bounds X set136 set255) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 404616347647∈X
  · exact node101 c (admitChoice h (req 404616347647 hp) (kill404616347647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node102 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node98 {X : Finset ℕ} (c : Context X) (h : Bounds X set136 set256) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 88114671487∈X
  · exact node99 c (admitChoice h (req 88114671487 hp) (kill88114671487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node100 c (exclude h req hp (by decide +kernel))
end FermatFixed8039Box
