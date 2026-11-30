import BinaryFixed8039Clash1
import BinaryFixed8039Clash2
import BinaryFixed8039Sets0
import BinaryFixed8039Sets4
import BinaryFixed8039Sets5
import BinaryLookahead54Sets0
import BinaryLookahead54Tree01
import BinaryLookahead54Tree22
import BinaryLookahead54Tree23
import BinaryLookahead8039Window

/-! Finite comparison for a lower bound of 54 ordinary primes. -/
namespace FermatFixed8039FiftyFour
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest FermatFixedPool8039Large
open FermatFixed8039Box (forces support nonnegative)
open FermatFixed8039Look (Context)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n288 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set15 FermatFixed8039Box.set345) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 98783263∈X
  · exact n289 c (admitChoice h (req 98783263 hp) (FermatFixed8039Box.kill98783263 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n298 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n24 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set15 FermatFixed8039Box.set372) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 67108351∈X
  · exact n25 c (admitChoice h (req 67108351 hp) (FermatFixed8039Box.kill67108351 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n288 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n22 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set15 FermatFixed8039Box.set428) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 16777183∈X
  · exact n23 c (admitChoice h (req 16777183 hp) (FermatFixed8039Box.kill16777183 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n24 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n310 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X extra4 extra51) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n312 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X extra7 extra53) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n313 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set58 extra52) : False := by
  exact c.close FermatFixed8039Box.set58 extra52 h 3161065447 32 28523944375471342918186423932746525468203902183266994773188149248 14261972193095895982591903973714034246453112991901598665361739659 [85142536134,521084512522] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n311 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set58 extra53) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 2147483647∈X
  · exact n312 c (admitChoice h (req 2147483647 hp) (FermatFixed8039Box.kill2147483647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n313 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n309 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set58 FermatFixed8039Box.set398) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 2079620083∈X
  · exact n310 c (admitChoice h (req 2079620083 hp) (FermatFixed8039Box.kill2079620083 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n311 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n315 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set66 FermatFixed8039Box.set393) : False := by
  exact c.close FermatFixed8039Box.set66 FermatFixed8039Box.set393 h 2147483647 32 6963853607292808329635357405455694694385718306461668645797888 3481926806523491200410477401925375006923524729964879628379387 [38727246145,85960594151] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n317 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set73 FermatFixed8039Box.set396) : False := by
  exact c.close FermatFixed8039Box.set73 FermatFixed8039Box.set396 h 3161065447 32 57047018282524068220585790587194296140629291346341326867438501888 28523509165264208244071759125697845677705751777645715882310700939 [38027900647,59032058608] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n318 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set50 FermatFixed8039Box.set395) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n316 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set50 FermatFixed8039Box.set396) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 2147483647∈X
  · exact n317 c (admitChoice h (req 2147483647 hp) (FermatFixed8039Box.kill2147483647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n318 c (exclude h req hp (by decide +kernel))

end FermatFixed8039FiftyFour
