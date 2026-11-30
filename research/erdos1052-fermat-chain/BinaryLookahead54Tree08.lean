import BinaryFixed8039Clash3
import BinaryFixed8039Clash4
import BinaryFixed8039Sets0
import BinaryFixed8039Sets1
import BinaryFixed8039Sets2
import BinaryFixed8039Sets3
import BinaryFixed8039Sets4
import BinaryLookahead54Tree07
import BinaryLookahead8039Window

/-! Finite comparison for a lower bound of 54 ordinary primes. -/
namespace FermatFixed8039FiftyFour
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest FermatFixedPool8039Large
open FermatFixed8039Box (forces support nonnegative)
open FermatFixed8039Look (Context)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n123 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set146 FermatFixed8039Box.set201) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 39444906847∈X
  · exact n124 c (admitChoice h (req 39444906847 hp) (FermatFixed8039Box.kill39444906847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n125 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n126 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set115 FermatFixed8039Box.set199) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n122 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set115 FermatFixed8039Box.set201) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 34360786951∈X
  · exact n123 c (admitChoice h (req 34360786951 hp) (FermatFixed8039Box.kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n126 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n118 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set115 FermatFixed8039Box.set205) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 33273350167∈X
  · exact n119 c (admitChoice h (req 33273350167 hp) (FermatFixed8039Box.kill33273350167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n122 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n127 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set97 FermatFixed8039Box.set203) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n117 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set97 FermatFixed8039Box.set205) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 17180131327∈X
  · exact n118 c (admitChoice h (req 17180131327 hp) (FermatFixed8039Box.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n127 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n128 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set79 FermatFixed8039Box.set325) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n116 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set79 FermatFixed8039Box.set327) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 7482723967∈X
  · exact n117 c (admitChoice h (req 7482723967 hp) (FermatFixed8039Box.kill7482723967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n128 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n78 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set79 FermatFixed8039Box.set329) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 5091590143∈X
  · exact n79 c (admitChoice h (req 5091590143 hp) (FermatFixed8039Box.kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n116 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n131 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set98 FermatFixed8039Box.set194) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n132 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set87 FermatFixed8039Box.set276) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n130 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set87 FermatFixed8039Box.set278) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 7482723967∈X
  · exact n131 c (admitChoice h (req 7482723967 hp) (FermatFixed8039Box.kill7482723967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n132 c (exclude h req hp (by decide +kernel))

end FermatFixed8039FiftyFour
