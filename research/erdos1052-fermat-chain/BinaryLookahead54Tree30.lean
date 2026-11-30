import BinaryFixed8039Clash1
import BinaryFixed8039Clash2
import BinaryFixed8039Sets0
import BinaryFixed8039Sets2
import BinaryFixed8039Sets4
import BinaryFixed8039Sets5
import BinaryLookahead54Tree28
import BinaryLookahead54Tree29
import BinaryLookahead8039Window

/-! Finite comparison for a lower bound of 54 ordinary primes. -/
namespace FermatFixed8039FiftyFour
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest FermatFixedPool8039Large
open FermatFixed8039Box (forces support nonnegative)
open FermatFixed8039Look (Context)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n375 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set32 FermatFixed8039Box.set381) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n361 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set32 FermatFixed8039Box.set384) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 197566591∈X
  · exact n362 c (admitChoice h (req 197566591 hp) (FermatFixed8039Box.kill197566591 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n375 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n376 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set20 FermatFixed8039Box.set419) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n360 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set20 FermatFixed8039Box.set420) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 116917561∈X
  · exact n361 c (admitChoice h (req 116917561 hp) (FermatFixed8039Box.kill116917561 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n376 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n350 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set20 FermatFixed8039Box.set421) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 116916223∈X
  · exact n351 c (admitChoice h (req 116916223 hp) (FermatFixed8039Box.kill116916223 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n360 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n377 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set19 FermatFixed8039Box.set408) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n349 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set19 FermatFixed8039Box.set422) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 33554167∈X
  · exact n350 c (admitChoice h (req 33554167 hp) (FermatFixed8039Box.kill33554167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n377 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n378 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set16 FermatFixed8039Box.set189) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n348 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set16 FermatFixed8039Box.set424) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 16777183∈X
  · exact n349 c (admitChoice h (req 16777183 hp) (FermatFixed8039Box.kill16777183 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n378 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n379 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set13 FermatFixed8039Box.set423) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n347 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set13 FermatFixed8039Box.set424) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 12347911∈X
  · exact n348 c (admitChoice h (req 12347911 hp) (FermatFixed8039Box.kill12347911 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n379 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n380 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set9 FermatFixed8039Box.set418) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)

end FermatFixed8039FiftyFour
