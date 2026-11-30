import BinaryFixed8039Clash2
import BinaryFixed8039Sets0
import BinaryFixed8039Sets4
import BinaryFixed8039Sets5
import BinaryLookahead54Sets0
import BinaryLookahead54Tree24
import BinaryLookahead8039Window

/-! Finite comparison for a lower bound of 54 ordinary primes. -/
namespace FermatFixed8039FiftyFour
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest FermatFixedPool8039Large
open FermatFixed8039Box (forces support nonnegative)
open FermatFixed8039Look (Context)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n314 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set50 FermatFixed8039Box.set397) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 2079620083∈X
  · exact n315 c (admitChoice h (req 2079620083 hp) (FermatFixed8039Box.kill2079620083 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n316 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n308 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set50 FermatFixed8039Box.set398) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 1073758207∈X
  · exact n309 c (admitChoice h (req 1073758207 hp) (FermatFixed8039Box.kill1073758207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n314 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n319 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set45 FermatFixed8039Box.set390) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n307 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set45 FermatFixed8039Box.set400) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 536866807∈X
  · exact n308 c (admitChoice h (req 536866807 hp) (FermatFixed8039Box.kill536866807 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n319 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n320 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set39 FermatFixed8039Box.set401) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n306 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set39 FermatFixed8039Box.set402) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 395133181∈X
  · exact n307 c (admitChoice h (req 395133181 hp) (FermatFixed8039Box.kill395133181 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n320 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n321 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set31 FermatFixed8039Box.set399) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n305 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set31 FermatFixed8039Box.set402) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 197566591∈X
  · exact n306 c (admitChoice h (req 197566591 hp) (FermatFixed8039Box.kill197566591 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n321 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n328 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X extra5 extra45) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n330 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X extra8 extra49) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n331 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X extra0 extra47) : False := by
  exact c.close extra0 extra47 h 3161065447 32 108810212613950130150552459460245229599776848538463572590592 54405106327428024173506829060299052972730821471949025500079 [85120367870,520228574616] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n329 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X extra0 extra49) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 2147483647∈X
  · exact n330 c (admitChoice h (req 2147483647 hp) (FermatFixed8039Box.kill2147483647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n331 c (exclude h req hp (by decide +kernel))

end FermatFixed8039FiftyFour
