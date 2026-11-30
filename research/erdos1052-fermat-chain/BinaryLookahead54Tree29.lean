import BinaryFixed8039Clash2
import BinaryFixed8039Sets0
import BinaryFixed8039Sets4
import BinaryLookahead54Sets0
import BinaryLookahead54Tree28
import BinaryLookahead8039Window

/-! Finite comparison for a lower bound of 54 ordinary primes. -/
namespace FermatFixed8039FiftyFour
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest FermatFixedPool8039Large
open FermatFixed8039Box (forces support nonnegative)
open FermatFixed8039Look (Context)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n367 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X extra3 extra41) : False := by
  exact c.close extra3 extra41 h 2147483647 32 6641248328488167123446805386977858251939504915677708288 3320624169275784570741397120395922318175465865502588591 [21118101657,29534317329] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n368 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set53 extra42) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n366 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set53 extra43) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 2079620083∈X
  · exact n367 c (admitChoice h (req 2079620083 hp) (FermatFixed8039Box.kill2079620083 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n368 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n364 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set53 FermatFixed8039Box.set382) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 1073758207∈X
  · exact n365 c (admitChoice h (req 1073758207 hp) (FermatFixed8039Box.kill1073758207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n366 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n371 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set67 FermatFixed8039Box.set377) : False := by
  exact c.close FermatFixed8039Box.set67 FermatFixed8039Box.set377 h 2147483647 32 222846715752514052489898641738940362883767978833290223652175872 111423358045097874774910176031890514200760857551116953575533753 [21117801103,29533710521] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n372 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set56 FermatFixed8039Box.set378) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n370 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set56 FermatFixed8039Box.set380) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 2079620083∈X
  · exact n371 c (admitChoice h (req 2079620083 hp) (FermatFixed8039Box.kill2079620083 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n372 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n373 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set46 FermatFixed8039Box.set379) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n369 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set46 FermatFixed8039Box.set380) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 1073758207∈X
  · exact n370 c (admitChoice h (req 1073758207 hp) (FermatFixed8039Box.kill1073758207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n373 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n363 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set46 FermatFixed8039Box.set382) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 1073733343∈X
  · exact n364 c (admitChoice h (req 1073733343 hp) (FermatFixed8039Box.kill1073733343 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n369 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n374 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set40 FermatFixed8039Box.set383) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n362 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set40 FermatFixed8039Box.set384) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 395133181∈X
  · exact n363 c (admitChoice h (req 395133181 hp) (FermatFixed8039Box.kill395133181 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n374 c (exclude h req hp (by decide +kernel))

end FermatFixed8039FiftyFour
