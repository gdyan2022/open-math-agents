import BinaryFixed8039Clash2
import BinaryFixed8039Sets0
import BinaryFixed8039Sets4
import BinaryLookahead54Sets0
import BinaryLookahead54Tree25
import BinaryLookahead8039Window

/-! Finite comparison for a lower bound of 54 ordinary primes. -/
namespace FermatFixed8039FiftyFour
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest FermatFixedPool8039Large
open FermatFixed8039Box (forces support nonnegative)
open FermatFixed8039Look (Context)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n327 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X extra0 FermatFixed8039Box.set385) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 2079620083∈X
  · exact n328 c (admitChoice h (req 2079620083 hp) (FermatFixed8039Box.kill2079620083 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n329 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n333 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X extra2 extra44) : False := by
  exact c.close extra2 extra44 h 2147483647 32 26564993313952668493787221547911433007758019662710833152 13282496667952850408134809216136416382797662520863716447 [38722659096,85937269194] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n335 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X extra6 extra48) : False := by
  exact c.close extra6 extra48 h 3161065447 32 217617104654403946764319574688698944628255048165669734449152 108808552418773651787442501987616093898247779394050304547759 [38023477761,59021057541] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n336 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set51 extra46) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n334 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set51 extra48) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 2147483647∈X
  · exact n335 c (admitChoice h (req 2147483647 hp) (FermatFixed8039Box.kill2147483647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n336 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n332 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set51 extra50) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 2079620083∈X
  · exact n333 c (admitChoice h (req 2079620083 hp) (FermatFixed8039Box.kill2079620083 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n334 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n326 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set51 FermatFixed8039Box.set385) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 1073758207∈X
  · exact n327 c (admitChoice h (req 1073758207 hp) (FermatFixed8039Box.kill1073758207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n332 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n337 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set47 FermatFixed8039Box.set376) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n325 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set47 FermatFixed8039Box.set387) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 536866807∈X
  · exact n326 c (admitChoice h (req 536866807 hp) (FermatFixed8039Box.kill536866807 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n337 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n338 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set42 FermatFixed8039Box.set388) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n324 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set42 FermatFixed8039Box.set389) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 395133181∈X
  · exact n325 c (admitChoice h (req 395133181 hp) (FermatFixed8039Box.kill395133181 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n338 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n339 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set35 FermatFixed8039Box.set386) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)

end FermatFixed8039FiftyFour
