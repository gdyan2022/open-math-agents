import BinaryFixed8039Clash1
import BinaryFixed8039Clash2
import BinaryFixed8039Sets0
import BinaryFixed8039Sets4
import BinaryFixed8039Sets5
import BinaryLookahead54Sets0
import BinaryLookahead54Tree00
import BinaryLookahead54Tree24
import BinaryLookahead54Tree27
import BinaryLookahead8039Window

/-! Finite comparison for a lower bound of 54 ordinary primes. -/
namespace FermatFixed8039FiftyFour
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest FermatFixedPool8039Large
open FermatFixed8039Box (forces support nonnegative)
open FermatFixed8039Look (Context)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n21 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set12 FermatFixed8039Box.set428) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 12347911∈X
  · exact n22 c (admitChoice h (req 12347911 hp) (FermatFixed8039Box.kill12347911 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n301 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n19 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set12 FermatFixed8039Box.set430) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 4194271∈X
  · exact n20 c (admitChoice h (req 4194271 hp) (FermatFixed8039Box.kill4194271 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n21 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n355 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set59 FermatFixed8039Box.set392) : False := by
  exact c.close FermatFixed8039Box.set59 FermatFixed8039Box.set392 h 2079620083 32 7130986093867835729546605983186631367050975545816748693297037312 3565493050730235692752780440446195245559558030690678553065651227 [30054327059,53092967689] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n356 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set52 FermatFixed8039Box.set391) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n354 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set52 FermatFixed8039Box.set392) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 1073758207∈X
  · exact n355 c (admitChoice h (req 1073758207 hp) (FermatFixed8039Box.kill1073758207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n356 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n357 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set44 FermatFixed8039Box.set403) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n353 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set44 FermatFixed8039Box.set405) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 1073733343∈X
  · exact n354 c (admitChoice h (req 1073733343 hp) (FermatFixed8039Box.kill1073733343 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n357 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n358 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set37 FermatFixed8039Box.set406) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n352 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set37 FermatFixed8039Box.set407) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 395133181∈X
  · exact n353 c (admitChoice h (req 395133181 hp) (FermatFixed8039Box.kill395133181 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n358 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n359 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set27 FermatFixed8039Box.set404) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n351 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set27 FermatFixed8039Box.set407) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 197566591∈X
  · exact n352 c (admitChoice h (req 197566591 hp) (FermatFixed8039Box.kill197566591 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n359 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n365 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X extra1 FermatFixed8039Box.set382) : False := by
  exact c.close extra1 FermatFixed8039Box.set382 h 2079620083 32 27202553153487532537638114865061307399944212134615893147648 13601276591226900822982743909566934628580966635400718687487 [30051564410,53084068691] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatFixed8039FiftyFour
