import BinaryFixed8039Clash0
import BinaryFixed8039Clash1
import BinaryFixed8039Sets0
import BinaryFixed8039Sets4
import BinaryFixed8039Sets5
import BinaryLookahead54Tree00
import BinaryLookahead54Tree28
import BinaryLookahead54Tree30
import BinaryLookahead8039Window

/-! Finite comparison for a lower bound of 54 ordinary primes. -/
namespace FermatFixed8039FiftyFour
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest FermatFixedPool8039Large
open FermatFixed8039Box (forces support nonnegative)
open FermatFixed8039Look (Context)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n346 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set9 FermatFixed8039Box.set425) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 4194271∈X
  · exact n347 c (admitChoice h (req 4194271 hp) (FermatFixed8039Box.kill4194271 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n380 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n18 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set9 FermatFixed8039Box.set430) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 3086977∈X
  · exact n19 c (admitChoice h (req 3086977 hp) (FermatFixed8039Box.kill3086977 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n346 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n16 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set9 FermatFixed8039Box.set431) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 1048573∈X
  · exact n17 c (admitChoice h (req 1048573 hp) (FermatFixed8039Box.kill1048573 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n18 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n14 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set9 FermatFixed8039Box.set434) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 1015423∈X
  · exact n15 c (admitChoice h (req 1015423 hp) (FermatFixed8039Box.kill1015423 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n16 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n381 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set7 FermatFixed8039Box.set375) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n13 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set7 FermatFixed8039Box.set434) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 524287∈X
  · exact n14 c (admitChoice h (req 524287 hp) (FermatFixed8039Box.kill524287 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n381 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n382 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set5 FermatFixed8039Box.set433) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n12 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set5 FermatFixed8039Box.set434) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 262147∈X
  · exact n13 c (admitChoice h (req 262147 hp) (FermatFixed8039Box.kill262147 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n382 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n383 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set2 FermatFixed8039Box.set439) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n11 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set2 FermatFixed8039Box.set441) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 155383∈X
  · exact n12 c (admitChoice h (req 155383 hp) (FermatFixed8039Box.kill155383 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n383 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n384 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set0 FermatFixed8039Box.set438) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n10 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set0 FermatFixed8039Box.set441) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 131071∈X
  · exact n11 c (admitChoice h (req 131071 hp) (FermatFixed8039Box.kill131071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n384 c (exclude h req hp (by decide +kernel))

end FermatFixed8039FiftyFour
