import BinaryFixed8039Clash2
import BinaryFixed8039Clash3
import BinaryFixed8039Sets0
import BinaryFixed8039Sets1
import BinaryFixed8039Sets2
import BinaryFixed8039Sets3
import BinaryFixed8039Sets4
import BinaryFixed8039Sets5
import BinaryFixed8039Tree09
import BinaryFixed8039Tree11
import BinaryFixed8039Tree13

namespace FermatFixed8039Box
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual FermatFixedPool8039Large

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node193 {X : Finset ℕ} (c : Context X) (h : Bounds X set107 set348) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 33273350167∈X
  · exact node194 c (admitChoice h (req 33273350167 hp) (kill33273350167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node195 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node187 {X : Finset ℕ} (c : Context X) (h : Bounds X set107 set354) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 25288523647∈X
  · exact node188 c (admitChoice h (req 25288523647 hp) (kill25288523647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node193 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node196 {X : Finset ℕ} (c : Context X) (h : Bounds X set57 set352) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node186 {X : Finset ℕ} (c : Context X) (h : Bounds X set57 set354) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 17180131327∈X
  · exact node187 c (admitChoice h (req 17180131327 hp) (kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node196 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node164 {X : Finset ℕ} (c : Context X) (h : Bounds X set57 set355) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 7482723967∈X
  · exact node165 c (admitChoice h (req 7482723967 hp) (kill7482723967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node186 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node140 {X : Finset ℕ} (c : Context X) (h : Bounds X set57 set357) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 5091590143∈X
  · exact node141 c (admitChoice h (req 5091590143 hp) (kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node164 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node138 {X : Finset ℕ} (c : Context X) (h : Bounds X set57 set360) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 4295032831∈X
  · exact node139 c (admitChoice h (req 4295032831 hp) (kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node140 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node136 {X : Finset ℕ} (c : Context X) (h : Bounds X set57 set362) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 2147483647∈X
  · exact node137 c (admitChoice h (req 2147483647 hp) (kill2147483647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node138 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node134 {X : Finset ℕ} (c : Context X) (h : Bounds X set57 set364) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 2079620083∈X
  · exact node135 c (admitChoice h (req 2079620083 hp) (kill2079620083 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node136 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node132 {X : Finset ℕ} (c : Context X) (h : Bounds X set57 set366) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 1108813087∈X
  · exact node133 c (admitChoice h (req 1108813087 hp) (kill1108813087 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node134 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node199 {X : Finset ℕ} (c : Context X) (h : Bounds X set69 set281) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node201 {X : Finset ℕ} (c : Context X) (h : Bounds X set75 set284) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))
end FermatFixed8039Box
