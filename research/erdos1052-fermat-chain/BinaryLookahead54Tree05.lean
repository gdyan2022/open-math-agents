import BinaryFixed8039Clash4
import BinaryFixed8039Sets1
import BinaryFixed8039Sets2
import BinaryFixed8039Sets3
import BinaryLookahead54Tree04
import BinaryLookahead8039Window

/-! Finite comparison for a lower bound of 54 ordinary primes. -/
namespace FermatFixed8039FiftyFour
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest FermatFixedPool8039Large
open FermatFixed8039Box (forces support nonnegative)
open FermatFixed8039Look (Context)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n92 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set126 FermatFixed8039Box.set206) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n90 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set126 FermatFixed8039Box.set207) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 119723583487∈X
  · exact n91 c (admitChoice h (req 119723583487 hp) (FermatFixed8039Box.kill119723583487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n92 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n88 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set126 FermatFixed8039Box.set208) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 88114671487∈X
  · exact n89 c (admitChoice h (req 88114671487 hp) (FermatFixed8039Box.kill88114671487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n90 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n86 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set126 FermatFixed8039Box.set213) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 34360786951∈X
  · exact n87 c (admitChoice h (req 34360786951 hp) (FermatFixed8039Box.kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n88 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n84 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set126 FermatFixed8039Box.set270) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 34360131583∈X
  · exact n85 c (admitChoice h (req 34360131583 hp) (FermatFixed8039Box.kill34360131583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n86 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n95 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set149 FermatFixed8039Box.set269) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n97 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set158 FermatFixed8039Box.set253) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n99 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set162 FermatFixed8039Box.set181) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n101 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set168 FermatFixed8039Box.set180) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n102 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set136 FermatFixed8039Box.set254) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n100 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set136 FermatFixed8039Box.set255) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 404616347647∈X
  · exact n101 c (admitChoice h (req 404616347647 hp) (FermatFixed8039Box.kill404616347647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n102 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n98 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set136 FermatFixed8039Box.set256) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 88114671487∈X
  · exact n99 c (admitChoice h (req 88114671487 hp) (FermatFixed8039Box.kill88114671487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n100 c (exclude h req hp (by decide +kernel))

end FermatFixed8039FiftyFour
