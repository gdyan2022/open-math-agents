import BinaryFixed8039Clash1
import BinaryFixed8039Clash2
import BinaryFixed8039Sets0
import BinaryFixed8039Sets1
import BinaryFixed8039Sets2
import BinaryFixed8039Sets3
import BinaryFixed8039Sets4
import BinaryFixed8039Sets5
import BinaryFixed8039Tree01
import BinaryFixed8039Tree09
import BinaryFixed8039Tree19

namespace FermatFixed8039Box
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual FermatFixedPool8039Large

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node249 {X : Finset ℕ} (c : Context X) (h : Bounds X set54 set342) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 1108813087∈X
  · exact node250 c (admitChoice h (req 1108813087 hp) (kill1108813087 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node259 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node260 {X : Finset ℕ} (c : Context X) (h : Bounds X set36 set341) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node248 {X : Finset ℕ} (c : Context X) (h : Bounds X set36 set342) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 1073758207∈X
  · exact node249 c (admitChoice h (req 1073758207 hp) (kill1073758207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node260 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node130 {X : Finset ℕ} (c : Context X) (h : Bounds X set36 set367) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 536866807∈X
  · exact node131 c (admitChoice h (req 536866807 hp) (kill536866807 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node248 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node32 {X : Finset ℕ} (c : Context X) (h : Bounds X set36 set368) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 395133181∈X
  · exact node33 c (admitChoice h (req 395133181 hp) (kill395133181 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node130 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node261 {X : Finset ℕ} (c : Context X) (h : Bounds X set21 set349) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node31 {X : Finset ℕ} (c : Context X) (h : Bounds X set21 set368) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 197566591∈X
  · exact node32 c (admitChoice h (req 197566591 hp) (kill197566591 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node261 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node29 {X : Finset ℕ} (c : Context X) (h : Bounds X set21 set369) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 116917561∈X
  · exact node30 c (admitChoice h (req 116917561 hp) (kill116917561 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node31 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node27 {X : Finset ℕ} (c : Context X) (h : Bounds X set21 set370) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 116916223∈X
  · exact node28 c (admitChoice h (req 116916223 hp) (kill116916223 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node29 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node25 {X : Finset ℕ} (c : Context X) (h : Bounds X set21 set371) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 98783263∈X
  · exact node26 c (admitChoice h (req 98783263 hp) (kill98783263 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node27 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node265 {X : Finset ℕ} (c : Context X) (h : Bounds X set38 set183) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node266 {X : Finset ℕ} (c : Context X) (h : Bounds X set30 set182) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
end FermatFixed8039Box
