import BinaryFixed8039Clash3
import BinaryFixed8039Clash4
import BinaryFixed8039Sets1
import BinaryFixed8039Sets2
import BinaryFixed8039Sets3
import BinaryLookahead54Sets0
import BinaryLookahead8039Window

/-! Finite comparison for a lower bound of 54 ordinary primes. -/
namespace FermatFixed8039FiftyFour
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest FermatFixedPool8039Large
open FermatFixed8039Box (forces support nonnegative)
open FermatFixed8039Look (Context)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n171 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set123 FermatFixed8039Box.set244) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n173 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set131 FermatFixed8039Box.set227) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n175 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set145 FermatFixed8039Box.set239) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n177 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set152 FermatFixed8039Box.set229) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n178 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set112 FermatFixed8039Box.set234) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n176 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set112 FermatFixed8039Box.set236) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 39444906847∈X
  · exact n177 c (admitChoice h (req 39444906847 hp) (FermatFixed8039Box.kill39444906847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n178 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n174 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set112 FermatFixed8039Box.set239) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 34360786951∈X
  · exact n175 c (admitChoice h (req 34360786951 hp) (FermatFixed8039Box.kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n176 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n172 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set112 FermatFixed8039Box.set242) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 33273350167∈X
  · exact n173 c (admitChoice h (req 33273350167 hp) (FermatFixed8039Box.kill33273350167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n174 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n170 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set112 FermatFixed8039Box.set244) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 25288523647∈X
  · exact n171 c (admitChoice h (req 25288523647 hp) (FermatFixed8039Box.kill25288523647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n172 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n181 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set133 FermatFixed8039Box.set228) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n184 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X extra12 extra33) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n186 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X extra13 extra23) : False := by
  exact upper_fail h c.high (by decide +kernel)

end FermatFixed8039FiftyFour
