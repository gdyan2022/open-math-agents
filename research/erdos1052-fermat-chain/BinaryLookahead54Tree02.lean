import BinaryFixed8039Clash3
import BinaryFixed8039Clash4
import BinaryFixed8039Sets1
import BinaryFixed8039Sets2
import BinaryFixed8039Sets3
import BinaryFixed8039Sets4
import BinaryLookahead54Tree01
import BinaryLookahead8039Window

/-! Finite comparison for a lower bound of 54 ordinary primes. -/
namespace FermatFixed8039FiftyFour
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest FermatFixedPool8039Large
open FermatFixed8039Box (forces support nonnegative)
open FermatFixed8039Look (Context)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n52 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set128 FermatFixed8039Box.set191) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n54 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set143 FermatFixed8039Box.set200) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n56 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set151 FermatFixed8039Box.set193) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n57 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set96 FermatFixed8039Box.set197) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n55 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set96 FermatFixed8039Box.set198) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 39444906847∈X
  · exact n56 c (admitChoice h (req 39444906847 hp) (FermatFixed8039Box.kill39444906847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n57 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n53 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set96 FermatFixed8039Box.set200) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 34360786951∈X
  · exact n54 c (admitChoice h (req 34360786951 hp) (FermatFixed8039Box.kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n55 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n51 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set96 FermatFixed8039Box.set202) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 33273350167∈X
  · exact n52 c (admitChoice h (req 33273350167 hp) (FermatFixed8039Box.kill33273350167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n53 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n49 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set96 FermatFixed8039Box.set204) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 17180131327∈X
  · exact n50 c (admitChoice h (req 17180131327 hp) (FermatFixed8039Box.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n51 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n61 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set140 FermatFixed8039Box.set268) : False := by
  exact c.close FermatFixed8039Box.set140 FermatFixed8039Box.set268 h 34360786951 32 11006598595037971902362161322382750462098143194237147623868350823661568 5503299297694017863765687814234200121838032857681009838179021560551457 [1006134109636,11473140398670] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n62 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set130 FermatFixed8039Box.set214) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n60 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set130 FermatFixed8039Box.set272) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 34360131583∈X
  · exact n61 c (admitChoice h (req 34360131583 hp) (FermatFixed8039Box.kill34360131583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n62 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n65 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set150 FermatFixed8039Box.set322) : False := by
  exact c.close FermatFixed8039Box.set150 FermatFixed8039Box.set322 h 39444906847 32 47274423673785284610903546343081034703491731151496422958489179093428607324782592 23637211837666903882329666265334261609759739935118951400217002991735861501417491 [976918913961,4186796143111] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatFixed8039FiftyFour
