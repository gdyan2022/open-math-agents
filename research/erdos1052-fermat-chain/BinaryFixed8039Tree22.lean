import BinaryFixed8039Clash1
import BinaryFixed8039Clash2
import BinaryFixed8039Sets0
import BinaryFixed8039Sets1
import BinaryFixed8039Sets2
import BinaryFixed8039Sets3
import BinaryFixed8039Sets4
import BinaryFixed8039Sets5
import BinaryFixed8039Tree01
import BinaryFixed8039Tree21

namespace FermatFixed8039Box
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual FermatFixedPool8039Large

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node22 {X : Finset ℕ} (c : Context X) (h : Bounds X set15 set428) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 16777183∈X
  · exact node23 c (admitChoice h (req 16777183 hp) (kill16777183 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node24 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node283 {X : Finset ℕ} (c : Context X) (h : Bounds X set58 set398) : goalBox X := by
  exact c.fail set58 h.lower 28523944375471342918186423932746525468203902183266994773188149248 14261972193095895982591903973714034246453112991901598665361739659 30 220 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node285 {X : Finset ℕ} (c : Context X) (h : Bounds X set66 set393) : goalBox X := by
  exact c.fail set66 h.lower 6963853607292808329635357405455694694385718306461668645797888 3481926806523491200410477401925375006923524729964879628379387 30 208 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node287 {X : Finset ℕ} (c : Context X) (h : Bounds X set73 set396) : goalBox X := by
  exact c.fail set73 h.lower 57047018282524068220585790587194296140629291346341326867438501888 28523509165264208244071759125697845677705751777645715882310700939 30 221 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node288 {X : Finset ℕ} (c : Context X) (h : Bounds X set50 set395) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node286 {X : Finset ℕ} (c : Context X) (h : Bounds X set50 set396) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 2147483647∈X
  · exact node287 c (admitChoice h (req 2147483647 hp) (kill2147483647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node288 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node284 {X : Finset ℕ} (c : Context X) (h : Bounds X set50 set397) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 2079620083∈X
  · exact node285 c (admitChoice h (req 2079620083 hp) (kill2079620083 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node286 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node282 {X : Finset ℕ} (c : Context X) (h : Bounds X set50 set398) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 1073758207∈X
  · exact node283 c (admitChoice h (req 1073758207 hp) (kill1073758207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node284 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node289 {X : Finset ℕ} (c : Context X) (h : Bounds X set45 set390) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node281 {X : Finset ℕ} (c : Context X) (h : Bounds X set45 set400) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 536866807∈X
  · exact node282 c (admitChoice h (req 536866807 hp) (kill536866807 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node289 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node290 {X : Finset ℕ} (c : Context X) (h : Bounds X set39 set401) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node280 {X : Finset ℕ} (c : Context X) (h : Bounds X set39 set402) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 395133181∈X
  · exact node281 c (admitChoice h (req 395133181 hp) (kill395133181 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node290 c (exclude h req hp (by decide +kernel))
end FermatFixed8039Box
