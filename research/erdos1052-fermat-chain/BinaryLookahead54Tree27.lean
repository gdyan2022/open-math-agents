import BinaryFixed8039Clash1
import BinaryFixed8039Clash2
import BinaryFixed8039Sets0
import BinaryFixed8039Sets2
import BinaryFixed8039Sets4
import BinaryFixed8039Sets5
import BinaryLookahead54Tree25
import BinaryLookahead54Tree26
import BinaryLookahead8039Window

/-! Finite comparison for a lower bound of 54 ordinary primes. -/
namespace FermatFixed8039FiftyFour
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest FermatFixedPool8039Large
open FermatFixed8039Box (forces support nonnegative)
open FermatFixed8039Look (Context)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n323 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set35 FermatFixed8039Box.set389) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 197566591∈X
  · exact n324 c (admitChoice h (req 197566591 hp) (FermatFixed8039Box.kill197566591 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n339 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n340 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set25 FermatFixed8039Box.set411) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n322 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set25 FermatFixed8039Box.set412) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 116917561∈X
  · exact n323 c (admitChoice h (req 116917561 hp) (FermatFixed8039Box.kill116917561 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n340 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n304 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set25 FermatFixed8039Box.set414) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 116916223∈X
  · exact n305 c (admitChoice h (req 116916223 hp) (FermatFixed8039Box.kill116916223 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n322 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n342 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set29 FermatFixed8039Box.set394) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n343 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set22 FermatFixed8039Box.set410) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n341 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set22 FermatFixed8039Box.set413) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 116916223∈X
  · exact n342 c (admitChoice h (req 116916223 hp) (FermatFixed8039Box.kill116916223 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n343 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n303 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set22 FermatFixed8039Box.set415) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 98783263∈X
  · exact n304 c (admitChoice h (req 98783263 hp) (FermatFixed8039Box.kill98783263 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n341 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n344 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set17 FermatFixed8039Box.set409) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n302 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set17 FermatFixed8039Box.set416) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 67108351∈X
  · exact n303 c (admitChoice h (req 67108351 hp) (FermatFixed8039Box.kill67108351 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n344 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n345 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set12 FermatFixed8039Box.set188) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n301 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set12 FermatFixed8039Box.set417) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 16777183∈X
  · exact n302 c (admitChoice h (req 16777183 hp) (FermatFixed8039Box.kill16777183 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n345 c (exclude h req hp (by decide +kernel))

end FermatFixed8039FiftyFour
