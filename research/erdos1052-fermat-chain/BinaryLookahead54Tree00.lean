import BinaryFixed8039Clash0
import BinaryFixed8039Sets0
import BinaryFixed8039Sets4
import BinaryFixed8039Sets5
import BinaryLookahead8039Window

/-! Finite comparison for a lower bound of 54 ordinary primes. -/
namespace FermatFixed8039FiftyFour
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest FermatFixedPool8039Large
open FermatFixed8039Box (forces support nonnegative)
open FermatFixed8039Look (Context)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n2 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set3 FermatFixed8039Box.set440) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n4 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set4 FermatFixed8039Box.set426) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n7 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set8 FermatFixed8039Box.set436) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n8 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set6 FermatFixed8039Box.set435) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n6 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set6 FermatFixed8039Box.set436) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 524287∈X
  · exact n7 c (admitChoice h (req 524287 hp) (FermatFixed8039Box.kill524287 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n9 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set1 FermatFixed8039Box.set374) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n5 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set1 FermatFixed8039Box.set436) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 262147∈X
  · exact n6 c (admitChoice h (req 262147 hp) (FermatFixed8039Box.kill262147 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n9 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n3 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set1 FermatFixed8039Box.set437) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 155383∈X
  · exact n4 c (admitChoice h (req 155383 hp) (FermatFixed8039Box.kill155383 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n1 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set1 FermatFixed8039Box.set440) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 131071∈X
  · exact n2 c (admitChoice h (req 131071 hp) (FermatFixed8039Box.kill131071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n15 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set10 FermatFixed8039Box.set432) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n17 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set11 FermatFixed8039Box.set373) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n20 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set14 FermatFixed8039Box.set429) : False := by
  exact upper_fail h c.high (by decide +kernel)

end FermatFixed8039FiftyFour
