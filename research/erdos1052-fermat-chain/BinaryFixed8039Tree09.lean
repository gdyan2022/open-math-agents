import BinaryFixed8039Clash2
import BinaryFixed8039Sets0
import BinaryFixed8039Sets1
import BinaryFixed8039Sets2
import BinaryFixed8039Sets3
import BinaryFixed8039Sets4
import BinaryFixed8039Sets5
import BinaryFixed8039Tree01
import BinaryFixed8039Tree08

namespace FermatFixed8039Box
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual FermatFixedPool8039Large

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node41 {X : Finset ℕ} (c : Context X) (h : Bounds X set43 set336) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 2147483647∈X
  · exact node42 c (admitChoice h (req 2147483647 hp) (kill2147483647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node43 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node39 {X : Finset ℕ} (c : Context X) (h : Bounds X set43 set337) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 2079620083∈X
  · exact node40 c (admitChoice h (req 2079620083 hp) (kill2079620083 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node41 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node37 {X : Finset ℕ} (c : Context X) (h : Bounds X set43 set338) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 1108813087∈X
  · exact node38 c (admitChoice h (req 1108813087 hp) (kill1108813087 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node39 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node35 {X : Finset ℕ} (c : Context X) (h : Bounds X set43 set339) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 1073758207∈X
  · exact node36 c (admitChoice h (req 1073758207 hp) (kill1073758207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node37 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node33 {X : Finset ℕ} (c : Context X) (h : Bounds X set43 set351) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 536866807∈X
  · exact node34 c (admitChoice h (req 536866807 hp) (kill536866807 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node35 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node133 {X : Finset ℕ} (c : Context X) (h : Bounds X set63 set286) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node135 {X : Finset ℕ} (c : Context X) (h : Bounds X set68 set308) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node137 {X : Finset ℕ} (c : Context X) (h : Bounds X set74 set362) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node139 {X : Finset ℕ} (c : Context X) (h : Bounds X set80 set360) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node142 {X : Finset ℕ} (c : Context X) (h : Bounds X set99 set232) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node144 {X : Finset ℕ} (c : Context X) (h : Bounds X set110 set312) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node146 {X : Finset ℕ} (c : Context X) (h : Bounds X set117 set311) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))
end FermatFixed8039Box
