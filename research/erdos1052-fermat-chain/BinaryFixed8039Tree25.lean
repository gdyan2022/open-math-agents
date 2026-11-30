import BinaryFixed8039Clash2
import BinaryFixed8039Sets0
import BinaryFixed8039Sets1
import BinaryFixed8039Sets2
import BinaryFixed8039Sets3
import BinaryFixed8039Sets4
import BinaryFixed8039Sets5
import BinaryFixed8039Tree24

namespace FermatFixed8039Box
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual FermatFixedPool8039Large

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node314 {X : Finset ℕ} (c : Context X) (h : Bounds X set52 set392) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 1073758207∈X
  · exact node315 c (admitChoice h (req 1073758207 hp) (kill1073758207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node316 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node317 {X : Finset ℕ} (c : Context X) (h : Bounds X set44 set403) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node313 {X : Finset ℕ} (c : Context X) (h : Bounds X set44 set405) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 1073733343∈X
  · exact node314 c (admitChoice h (req 1073733343 hp) (kill1073733343 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node317 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node318 {X : Finset ℕ} (c : Context X) (h : Bounds X set37 set406) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node312 {X : Finset ℕ} (c : Context X) (h : Bounds X set37 set407) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 395133181∈X
  · exact node313 c (admitChoice h (req 395133181 hp) (kill395133181 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node318 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node319 {X : Finset ℕ} (c : Context X) (h : Bounds X set27 set404) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node311 {X : Finset ℕ} (c : Context X) (h : Bounds X set27 set407) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 197566591∈X
  · exact node312 c (admitChoice h (req 197566591 hp) (kill197566591 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node319 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node324 {X : Finset ℕ} (c : Context X) (h : Bounds X set53 set382) : goalBox X := by
  exact c.fail set53 h.lower 25333965273388189585450987178913660420600214061056 12666982661979226039091633140427242041634953143041 31 170 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node327 {X : Finset ℕ} (c : Context X) (h : Bounds X set67 set377) : goalBox X := by
  exact c.fail set67 h.lower 222846715752514052489898641738940362883767978833290223652175872 111423358045097874774910176031890514200760857551116953575533753 30 213 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node328 {X : Finset ℕ} (c : Context X) (h : Bounds X set56 set378) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node326 {X : Finset ℕ} (c : Context X) (h : Bounds X set56 set380) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 2079620083∈X
  · exact node327 c (admitChoice h (req 2079620083 hp) (kill2079620083 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node328 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node329 {X : Finset ℕ} (c : Context X) (h : Bounds X set46 set379) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
end FermatFixed8039Box
