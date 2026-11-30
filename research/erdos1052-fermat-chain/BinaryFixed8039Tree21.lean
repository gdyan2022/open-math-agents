import BinaryFixed8039Clash1
import BinaryFixed8039Clash2
import BinaryFixed8039Sets0
import BinaryFixed8039Sets1
import BinaryFixed8039Sets2
import BinaryFixed8039Sets3
import BinaryFixed8039Sets4
import BinaryFixed8039Sets5
import BinaryFixed8039Tree20

namespace FermatFixed8039Box
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual FermatFixedPool8039Large

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node264 {X : Finset ℕ} (c : Context X) (h : Bounds X set30 set183) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 197566591∈X
  · exact node265 c (admitChoice h (req 197566591 hp) (kill197566591 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node266 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node269 {X : Finset ℕ} (c : Context X) (h : Bounds X set41 set172) : goalBox X := by
  exact False.elim (upper_fail h c.high (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node270 {X : Finset ℕ} (c : Context X) (h : Bounds X set34 set171) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node268 {X : Finset ℕ} (c : Context X) (h : Bounds X set34 set172) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 197566591∈X
  · exact node269 c (admitChoice h (req 197566591 hp) (kill197566591 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node270 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node271 {X : Finset ℕ} (c : Context X) (h : Bounds X set23 set184) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node267 {X : Finset ℕ} (c : Context X) (h : Bounds X set23 set185) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 116917561∈X
  · exact node268 c (admitChoice h (req 116917561 hp) (kill116917561 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node271 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node263 {X : Finset ℕ} (c : Context X) (h : Bounds X set23 set186) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 116916223∈X
  · exact node264 c (admitChoice h (req 116916223 hp) (kill116916223 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node267 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node273 {X : Finset ℕ} (c : Context X) (h : Bounds X set26 set266) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node274 {X : Finset ℕ} (c : Context X) (h : Bounds X set15 set343) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node272 {X : Finset ℕ} (c : Context X) (h : Bounds X set15 set344) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 116916223∈X
  · exact node273 c (admitChoice h (req 116916223 hp) (kill116916223 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node274 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node262 {X : Finset ℕ} (c : Context X) (h : Bounds X set15 set345) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 98783263∈X
  · exact node263 c (admitChoice h (req 98783263 hp) (kill98783263 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node272 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node24 {X : Finset ℕ} (c : Context X) (h : Bounds X set15 set372) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 67108351∈X
  · exact node25 c (admitChoice h (req 67108351 hp) (kill67108351 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node262 c (exclude h req hp (by decide +kernel))
end FermatFixed8039Box
