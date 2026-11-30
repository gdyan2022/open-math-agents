import BinaryFixed8039Clash3
import BinaryFixed8039Clash4
import BinaryFixed8039Sets1
import BinaryFixed8039Sets2
import BinaryFixed8039Sets3
import BinaryLookahead54Sets0
import BinaryLookahead54Tree04
import BinaryLookahead54Tree05
import BinaryLookahead54Tree06
import BinaryLookahead8039Window

/-! Finite comparison for a lower bound of 54 ordinary primes. -/
namespace FermatFixed8039FiftyFour
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest FermatFixedPool8039Large
open FermatFixed8039Box (forces support nonnegative)
open FermatFixed8039Look (Context)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n115 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set91 FermatFixed8039Box.set211) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n113 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set91 FermatFixed8039Box.set212) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 59860992511∈X
  · exact n114 c (admitChoice h (req 59860992511 hp) (FermatFixed8039Box.kill59860992511 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n115 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n103 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set91 FermatFixed8039Box.set219) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 34360786951∈X
  · exact n104 c (admitChoice h (req 34360786951 hp) (FermatFixed8039Box.kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n113 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n93 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set91 FermatFixed8039Box.set274) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 34360131583∈X
  · exact n94 c (admitChoice h (req 34360131583 hp) (FermatFixed8039Box.kill34360131583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n103 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n83 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set91 FermatFixed8039Box.set275) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 33273350167∈X
  · exact n84 c (admitChoice h (req 33273350167 hp) (FermatFixed8039Box.kill33273350167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n93 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n81 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set91 FermatFixed8039Box.set277) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 17180131327∈X
  · exact n82 c (admitChoice h (req 17180131327 hp) (FermatFixed8039Box.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n83 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n79 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set91 FermatFixed8039Box.set279) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 7482723967∈X
  · exact n80 c (admitChoice h (req 7482723967 hp) (FermatFixed8039Box.kill7482723967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n81 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n120 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X extra10 FermatFixed8039Box.set192) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n121 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set132 extra25) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n119 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set132 FermatFixed8039Box.set192) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 34360786951∈X
  · exact n120 c (admitChoice h (req 34360786951 hp) (FermatFixed8039Box.kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n121 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n124 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X extra11 extra26) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n125 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set146 extra27) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)

end FermatFixed8039FiftyFour
