import BinaryFixed8039Clash2
import BinaryFixed8039Clash3
import BinaryFixed8039Clash4
import BinaryFixed8039Sets0
import BinaryFixed8039Sets1
import BinaryFixed8039Sets2
import BinaryFixed8039Sets3
import BinaryLookahead54Sets0
import BinaryLookahead54Tree16
import BinaryLookahead8039Window

/-! Finite comparison for a lower bound of 54 ordinary primes. -/
namespace FermatFixed8039FiftyFour
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest FermatFixedPool8039Large
open FermatFixed8039Box (forces support nonnegative)
open FermatFixed8039Look (Context)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n227 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set81 FermatFixed8039Box.set283) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n228 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set61 FermatFixed8039Box.set282) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n226 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set61 FermatFixed8039Box.set283) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 4295032831∈X
  · exact n227 c (admitChoice h (req 4295032831 hp) (FermatFixed8039Box.kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n228 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n224 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set61 FermatFixed8039Box.set284) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 2147483647∈X
  · exact n225 c (admitChoice h (req 2147483647 hp) (FermatFixed8039Box.kill2147483647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n226 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n222 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set61 FermatFixed8039Box.set285) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 2079620083∈X
  · exact n223 c (admitChoice h (req 2079620083 hp) (FermatFixed8039Box.kill2079620083 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n224 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n232 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set84 FermatFixed8039Box.set307) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n234 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set89 FermatFixed8039Box.set298) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n237 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set106 FermatFixed8039Box.set225) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n239 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set113 FermatFixed8039Box.set224) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n242 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X extra9 FermatFixed8039Box.set223) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n243 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set119 extra31) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n241 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set119 FermatFixed8039Box.set223) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 34360786951∈X
  · exact n242 c (admitChoice h (req 34360786951 hp) (FermatFixed8039Box.kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n243 c (exclude h req hp (by decide +kernel))

end FermatFixed8039FiftyFour
