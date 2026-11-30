import BinaryFixed8039Clash3
import BinaryFixed8039Clash4
import BinaryFixed8039Sets1
import BinaryFixed8039Sets2
import BinaryFixed8039Sets3
import BinaryFixed8039Sets4
import BinaryLookahead54Tree12
import BinaryLookahead54Tree14
import BinaryLookahead8039Window

/-! Finite comparison for a lower bound of 54 ordinary primes. -/
namespace FermatFixed8039FiftyFour
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest FermatFixedPool8039Large
open FermatFixed8039Box (forces support nonnegative)
open FermatFixed8039Look (Context)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n208 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set127 FermatFixed8039Box.set226) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n209 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set94 FermatFixed8039Box.set238) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n207 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set94 FermatFixed8039Box.set241) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 33273350167∈X
  · exact n208 c (admitChoice h (req 33273350167 hp) (FermatFixed8039Box.kill33273350167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n209 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n179 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set94 FermatFixed8039Box.set243) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 25288523647∈X
  · exact n180 c (admitChoice h (req 25288523647 hp) (FermatFixed8039Box.kill25288523647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n207 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n169 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set94 FermatFixed8039Box.set244) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 17180131327∈X
  · exact n170 c (admitChoice h (req 17180131327 hp) (FermatFixed8039Box.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n179 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n213 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set134 FermatFixed8039Box.set291) : False := by
  exact c.close FermatFixed8039Box.set134 FermatFixed8039Box.set291 h 34360131583 32 5770715616984028516520871732679986536276208084165759550603680863442465456128 2885357808707083981143032618266622684700475135226636417261469879117969819187 [429309382283,682296054096] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n215 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set138 FermatFixed8039Box.set346) : False := by
  exact c.close FermatFixed8039Box.set138 FermatFixed8039Box.set346 h 34360786951 32 94547404668666323214677962468228899410349393250971804477090707266641354033201152 47273702337901801608784658066666145544896304366578444187532454542113620069507259 [423903356516,668305636526] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n216 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set121 FermatFixed8039Box.set319) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n214 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set121 FermatFixed8039Box.set353) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 34360131583∈X
  · exact n215 c (admitChoice h (req 34360131583 hp) (FermatFixed8039Box.kill34360131583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n216 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n212 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set121 FermatFixed8039Box.set354) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 33273350167∈X
  · exact n213 c (admitChoice h (req 33273350167 hp) (FermatFixed8039Box.kill33273350167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n214 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n218 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set129 FermatFixed8039Box.set290) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n219 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set107 FermatFixed8039Box.set347) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)

end FermatFixed8039FiftyFour
