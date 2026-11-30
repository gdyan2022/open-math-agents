import BinaryFixed8039Clash2
import BinaryFixed8039Clash3
import BinaryFixed8039Sets0
import BinaryFixed8039Sets1
import BinaryFixed8039Sets3
import BinaryFixed8039Sets4
import BinaryLookahead54Tree16
import BinaryLookahead54Tree17
import BinaryLookahead54Tree20
import BinaryLookahead8039Window

/-! Finite comparison for a lower bound of 54 ordinary primes. -/
namespace FermatFixed8039FiftyFour
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest FermatFixedPool8039Large
open FermatFixed8039Box (forces support nonnegative)
open FermatFixed8039Look (Context)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n265 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set48 FermatFixed8039Box.set361) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 2147483647∈X
  · exact n266 c (admitChoice h (req 2147483647 hp) (FermatFixed8039Box.kill2147483647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n273 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n229 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set48 FermatFixed8039Box.set363) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 2079620083∈X
  · exact n230 c (admitChoice h (req 2079620083 hp) (FermatFixed8039Box.kill2079620083 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n265 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n221 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set48 FermatFixed8039Box.set365) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 1108813087∈X
  · exact n222 c (admitChoice h (req 1108813087 hp) (FermatFixed8039Box.kill1108813087 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n229 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n135 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set48 FermatFixed8039Box.set366) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 1073758207∈X
  · exact n136 c (admitChoice h (req 1073758207 hp) (FermatFixed8039Box.kill1073758207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n221 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n279 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set85 FermatFixed8039Box.set262) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n281 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set104 FermatFixed8039Box.set260) : False := by
  exact c.close FermatFixed8039Box.set104 FermatFixed8039Box.set260 h 17180131327 32 5909212791791645200917372654264306213146837078185737779818169204165084627075072 2954606396358252350124042609713414987467098935794249471599403935521715574956547 [204457876578,315346114772] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n282 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set77 FermatFixed8039Box.set259) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n280 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set77 FermatFixed8039Box.set260) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 16636960663∈X
  · exact n281 c (admitChoice h (req 16636960663 hp) (FermatFixed8039Box.kill16636960663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n282 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n278 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set77 FermatFixed8039Box.set262) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 4295032831∈X
  · exact n279 c (admitChoice h (req 4295032831 hp) (FermatFixed8039Box.kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n280 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n283 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set70 FermatFixed8039Box.set261) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n277 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set70 FermatFixed8039Box.set262) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 2147483647∈X
  · exact n278 c (admitChoice h (req 2147483647 hp) (FermatFixed8039Box.kill2147483647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n283 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n284 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set62 FermatFixed8039Box.set264) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)

end FermatFixed8039FiftyFour
