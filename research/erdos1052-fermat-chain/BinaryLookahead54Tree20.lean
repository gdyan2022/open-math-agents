import BinaryFixed8039Clash2
import BinaryFixed8039Clash3
import BinaryFixed8039Sets0
import BinaryFixed8039Sets1
import BinaryFixed8039Sets2
import BinaryFixed8039Sets3
import BinaryFixed8039Sets4
import BinaryLookahead54Tree19
import BinaryLookahead8039Window

/-! Finite comparison for a lower bound of 54 ordinary primes. -/
namespace FermatFixed8039FiftyFour
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest FermatFixedPool8039Large
open FermatFixed8039Box (forces support nonnegative)
open FermatFixed8039Look (Context)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n257 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set82 FermatFixed8039Box.set306) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 5091590143∈X
  · exact n258 c (admitChoice h (req 5091590143 hp) (FermatFixed8039Box.kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n263 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n264 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set65 FermatFixed8039Box.set304) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n256 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set65 FermatFixed8039Box.set306) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 4295032831∈X
  · exact n257 c (admitChoice h (req 4295032831 hp) (FermatFixed8039Box.kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n264 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n230 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set65 FermatFixed8039Box.set307) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 2147483647∈X
  · exact n231 c (admitChoice h (req 2147483647 hp) (FermatFixed8039Box.kill2147483647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n256 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n269 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set102 FermatFixed8039Box.set233) : False := by
  exact c.close FermatFixed8039Box.set102 FermatFixed8039Box.set233 h 17180131327 32 11818245251471909299703097006877506507310103140393381178209668949270274383020032 5909122626357117606591210969685722736404569963935366310365558480780226665888573 [304415970063,660804013333] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n270 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set93 FermatFixed8039Box.set313) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n268 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set93 FermatFixed8039Box.set315) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 7482723967∈X
  · exact n269 c (admitChoice h (req 7482723967 hp) (FermatFixed8039Box.kill7482723967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n270 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n271 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set83 FermatFixed8039Box.set356) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n267 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set83 FermatFixed8039Box.set361) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 5091590143∈X
  · exact n268 c (admitChoice h (req 5091590143 hp) (FermatFixed8039Box.kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n271 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n272 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set72 FermatFixed8039Box.set358) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n266 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set72 FermatFixed8039Box.set361) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 4295032831∈X
  · exact n267 c (admitChoice h (req 4295032831 hp) (FermatFixed8039Box.kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n272 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n273 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set48 FermatFixed8039Box.set359) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)

end FermatFixed8039FiftyFour
