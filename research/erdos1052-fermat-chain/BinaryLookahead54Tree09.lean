import BinaryFixed8039Clash2
import BinaryFixed8039Clash3
import BinaryFixed8039Sets0
import BinaryFixed8039Sets3
import BinaryFixed8039Sets4
import BinaryLookahead54Tree01
import BinaryLookahead54Tree04
import BinaryLookahead54Tree08
import BinaryLookahead8039Window

/-! Finite comparison for a lower bound of 54 ordinary primes. -/
namespace FermatFixed8039FiftyFour
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest FermatFixedPool8039Large
open FermatFixed8039Box (forces support nonnegative)
open FermatFixed8039Look (Context)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n133 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set43 FermatFixed8039Box.set326) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n129 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set43 FermatFixed8039Box.set328) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 5091590143∈X
  · exact n130 c (admitChoice h (req 5091590143 hp) (FermatFixed8039Box.kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n133 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n77 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set43 FermatFixed8039Box.set329) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 4295032831∈X
  · exact n78 c (admitChoice h (req 4295032831 hp) (FermatFixed8039Box.kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n129 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n43 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set43 FermatFixed8039Box.set335) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 3161065447∈X
  · exact n44 c (admitChoice h (req 3161065447 hp) (FermatFixed8039Box.kill3161065447 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n77 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n41 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set43 FermatFixed8039Box.set336) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 2147483647∈X
  · exact n42 c (admitChoice h (req 2147483647 hp) (FermatFixed8039Box.kill2147483647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n43 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n39 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set43 FermatFixed8039Box.set337) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 2079620083∈X
  · exact n40 c (admitChoice h (req 2079620083 hp) (FermatFixed8039Box.kill2079620083 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n41 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n37 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set43 FermatFixed8039Box.set338) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 1108813087∈X
  · exact n38 c (admitChoice h (req 1108813087 hp) (FermatFixed8039Box.kill1108813087 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n39 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n35 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set43 FermatFixed8039Box.set339) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 1073758207∈X
  · exact n36 c (admitChoice h (req 1073758207 hp) (FermatFixed8039Box.kill1073758207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n37 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n33 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set43 FermatFixed8039Box.set351) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 536866807∈X
  · exact n34 c (admitChoice h (req 536866807 hp) (FermatFixed8039Box.kill536866807 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n35 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n137 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set63 FermatFixed8039Box.set286) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n139 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set68 FermatFixed8039Box.set308) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n141 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set74 FermatFixed8039Box.set362) : False := by
  exact upper_fail h c.high (by decide +kernel)

end FermatFixed8039FiftyFour
