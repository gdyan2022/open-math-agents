import BinaryFixed8039Clash1
import BinaryFixed8039Clash2
import BinaryFixed8039Sets0
import BinaryFixed8039Sets2
import BinaryFixed8039Sets3
import BinaryFixed8039Sets4
import BinaryLookahead8039Window

/-! Finite comparison for a lower bound of 54 ordinary primes. -/
namespace FermatFixed8039FiftyFour
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest FermatFixedPool8039Large
open FermatFixed8039Box (forces support nonnegative)
open FermatFixed8039Look (Context)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n291 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set38 FermatFixed8039Box.set183) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n292 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set30 FermatFixed8039Box.set182) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n290 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set30 FermatFixed8039Box.set183) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 197566591∈X
  · exact n291 c (admitChoice h (req 197566591 hp) (FermatFixed8039Box.kill197566591 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n292 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n295 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set41 FermatFixed8039Box.set172) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n296 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set34 FermatFixed8039Box.set171) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n294 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set34 FermatFixed8039Box.set172) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 197566591∈X
  · exact n295 c (admitChoice h (req 197566591 hp) (FermatFixed8039Box.kill197566591 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n296 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n297 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set23 FermatFixed8039Box.set184) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n293 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set23 FermatFixed8039Box.set185) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 116917561∈X
  · exact n294 c (admitChoice h (req 116917561 hp) (FermatFixed8039Box.kill116917561 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n297 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n289 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set23 FermatFixed8039Box.set186) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 116916223∈X
  · exact n290 c (admitChoice h (req 116916223 hp) (FermatFixed8039Box.kill116916223 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n293 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n299 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set26 FermatFixed8039Box.set266) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n300 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set15 FermatFixed8039Box.set343) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n298 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set15 FermatFixed8039Box.set344) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 116916223∈X
  · exact n299 c (admitChoice h (req 116916223 hp) (FermatFixed8039Box.kill116916223 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n300 c (exclude h req hp (by decide +kernel))

end FermatFixed8039FiftyFour
