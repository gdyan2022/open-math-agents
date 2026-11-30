import BinaryFixed8039Clash1
import BinaryFixed8039Clash2
import BinaryFixed8039Sets0
import BinaryFixed8039Sets3
import BinaryFixed8039Sets4
import BinaryLookahead54Tree01
import BinaryLookahead54Tree09
import BinaryLookahead54Tree21
import BinaryLookahead8039Window

/-! Finite comparison for a lower bound of 54 ordinary primes. -/
namespace FermatFixed8039FiftyFour
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest FermatFixedPool8039Large
open FermatFixed8039Box (forces support nonnegative)
open FermatFixed8039Look (Context)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n276 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set62 FermatFixed8039Box.set265) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 2079620083∈X
  · exact n277 c (admitChoice h (req 2079620083 hp) (FermatFixed8039Box.kill2079620083 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n284 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n285 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set54 FermatFixed8039Box.set340) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n275 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set54 FermatFixed8039Box.set342) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 1108813087∈X
  · exact n276 c (admitChoice h (req 1108813087 hp) (FermatFixed8039Box.kill1108813087 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n285 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n286 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set36 FermatFixed8039Box.set341) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n274 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set36 FermatFixed8039Box.set342) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 1073758207∈X
  · exact n275 c (admitChoice h (req 1073758207 hp) (FermatFixed8039Box.kill1073758207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n286 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n134 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set36 FermatFixed8039Box.set367) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 536866807∈X
  · exact n135 c (admitChoice h (req 536866807 hp) (FermatFixed8039Box.kill536866807 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n274 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n32 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set36 FermatFixed8039Box.set368) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 395133181∈X
  · exact n33 c (admitChoice h (req 395133181 hp) (FermatFixed8039Box.kill395133181 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n134 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n287 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set21 FermatFixed8039Box.set349) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n31 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set21 FermatFixed8039Box.set368) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 197566591∈X
  · exact n32 c (admitChoice h (req 197566591 hp) (FermatFixed8039Box.kill197566591 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n287 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n29 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set21 FermatFixed8039Box.set369) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 116917561∈X
  · exact n30 c (admitChoice h (req 116917561 hp) (FermatFixed8039Box.kill116917561 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n31 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n27 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set21 FermatFixed8039Box.set370) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 116916223∈X
  · exact n28 c (admitChoice h (req 116916223 hp) (FermatFixed8039Box.kill116916223 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n29 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n25 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set21 FermatFixed8039Box.set371) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 98783263∈X
  · exact n26 c (admitChoice h (req 98783263 hp) (FermatFixed8039Box.kill98783263 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n27 c (exclude h req hp (by decide +kernel))

end FermatFixed8039FiftyFour
