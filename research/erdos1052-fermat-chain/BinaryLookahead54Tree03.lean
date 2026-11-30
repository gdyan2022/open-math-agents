import BinaryFixed8039Clash3
import BinaryFixed8039Clash4
import BinaryFixed8039Sets1
import BinaryFixed8039Sets2
import BinaryFixed8039Sets3
import BinaryFixed8039Sets4
import BinaryLookahead54Tree02
import BinaryLookahead8039Window

/-! Finite comparison for a lower bound of 54 ordinary primes. -/
namespace FermatFixed8039FiftyFour
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest FermatFixedPool8039Large
open FermatFixed8039Box (forces support nonnegative)
open FermatFixed8039Look (Context)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n67 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set154 FermatFixed8039Box.set320) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n68 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set137 FermatFixed8039Box.set258) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n66 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set137 FermatFixed8039Box.set321) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 39444906847∈X
  · exact n67 c (admitChoice h (req 39444906847 hp) (FermatFixed8039Box.kill39444906847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n68 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n64 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set137 FermatFixed8039Box.set322) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 34360786951∈X
  · exact n65 c (admitChoice h (req 34360786951 hp) (FermatFixed8039Box.kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n66 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n71 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set155 FermatFixed8039Box.set317) : False := by
  exact c.close FermatFixed8039Box.set155 FermatFixed8039Box.set317 h 59860992511 32 11541607342232735500708873618916268238157160925658306386349897239606593585152 5770803671327046675413621464767591374512857347651755237048401445668796322587 [876526769018,1565470173047] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n72 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set144 FermatFixed8039Box.set220) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n70 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set144 FermatFixed8039Box.set318) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 39444906847∈X
  · exact n71 c (admitChoice h (req 39444906847 hp) (FermatFixed8039Box.kill39444906847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n72 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n73 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set109 FermatFixed8039Box.set316) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n69 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set109 FermatFixed8039Box.set318) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 34360786951∈X
  · exact n70 c (admitChoice h (req 34360786951 hp) (FermatFixed8039Box.kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n73 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n63 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set109 FermatFixed8039Box.set330) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 34360131583∈X
  · exact n64 c (admitChoice h (req 34360131583 hp) (FermatFixed8039Box.kill34360131583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n69 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n59 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set109 FermatFixed8039Box.set331) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 33273350167∈X
  · exact n60 c (admitChoice h (req 33273350167 hp) (FermatFixed8039Box.kill33273350167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n63 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n75 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set124 FermatFixed8039Box.set271) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)

end FermatFixed8039FiftyFour
