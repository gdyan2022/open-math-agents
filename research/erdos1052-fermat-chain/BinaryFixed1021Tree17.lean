import BinaryFixed1021Clash4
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
theorem node229 {X : Finset ℕ} (c : Context X) (h : Bounds X set131 set290) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node231 {X : Finset ℕ} (c : Context X) (h : Bounds X set145 set370) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node233 {X : Finset ℕ} (c : Context X) (h : Bounds X set164 set281) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node235 {X : Finset ℕ} (c : Context X) (h : Bounds X set169 set217) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node236 {X : Finset ℕ} (c : Context X) (h : Bounds X set108 set362) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node234 {X : Finset ℕ} (c : Context X) (h : Bounds X set108 set364) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 325865498407∈X
  · exact node235 c (admitChoice h (req 325865498407 hp) (kill325865498407 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node236 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node232 {X : Finset ℕ} (c : Context X) (h : Bounds X set108 set366) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 119723583487∈X
  · exact node233 c (admitChoice h (req 119723583487 hp) (kill119723583487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node234 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node230 {X : Finset ℕ} (c : Context X) (h : Bounds X set108 set370) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 34360786951∈X
  · exact node231 c (admitChoice h (req 34360786951 hp) (kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node232 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node228 {X : Finset ℕ} (c : Context X) (h : Bounds X set108 set375) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 34360131583∈X
  · exact node229 c (admitChoice h (req 34360131583 hp) (kill34360131583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node230 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node238 {X : Finset ℕ} (c : Context X) (h : Bounds X set128 set288) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node239 {X : Finset ℕ} (c : Context X) (h : Bounds X set73 set368) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node237 {X : Finset ℕ} (c : Context X) (h : Bounds X set73 set373) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 34360131583∈X
  · exact node238 c (admitChoice h (req 34360131583 hp) (kill34360131583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node239 c (exclude h req hp (by decide +kernel))
end FermatFixed1021Box
