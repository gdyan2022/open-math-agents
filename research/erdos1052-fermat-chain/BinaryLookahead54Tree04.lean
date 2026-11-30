import BinaryFixed8039Clash3
import BinaryFixed8039Sets0
import BinaryFixed8039Sets1
import BinaryFixed8039Sets2
import BinaryFixed8039Sets3
import BinaryFixed8039Sets4
import BinaryLookahead54Tree01
import BinaryLookahead54Tree02
import BinaryLookahead54Tree03
import BinaryLookahead8039Window

/-! Finite comparison for a lower bound of 54 ordinary primes. -/
namespace FermatFixed8039FiftyFour
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest FermatFixedPool8039Large
open FermatFixed8039Box (forces support nonnegative)
open FermatFixed8039Look (Context)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n76 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set78 FermatFixed8039Box.set323) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n74 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set78 FermatFixed8039Box.set324) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 33273350167∈X
  · exact n75 c (admitChoice h (req 33273350167 hp) (FermatFixed8039Box.kill33273350167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n76 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n58 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set78 FermatFixed8039Box.set331) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 17180131327∈X
  · exact n59 c (admitChoice h (req 17180131327 hp) (FermatFixed8039Box.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n74 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n48 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set78 FermatFixed8039Box.set332) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 7482723967∈X
  · exact n49 c (admitChoice h (req 7482723967 hp) (FermatFixed8039Box.kill7482723967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n58 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n46 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set78 FermatFixed8039Box.set333) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 5091590143∈X
  · exact n47 c (admitChoice h (req 5091590143 hp) (FermatFixed8039Box.kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n48 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n44 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set78 FermatFixed8039Box.set334) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 4295032831∈X
  · exact n45 c (admitChoice h (req 4295032831 hp) (FermatFixed8039Box.kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n46 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n80 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set100 FermatFixed8039Box.set195) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n82 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set111 FermatFixed8039Box.set277) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n85 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set139 FermatFixed8039Box.set267) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n87 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set148 FermatFixed8039Box.set213) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n89 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set161 FermatFixed8039Box.set173) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n91 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set165 FermatFixed8039Box.set190) : False := by
  exact upper_fail h c.high (by decide +kernel)

end FermatFixed8039FiftyFour
