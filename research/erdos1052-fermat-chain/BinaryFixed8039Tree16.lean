import BinaryFixed8039Clash3
import BinaryFixed8039Sets0
import BinaryFixed8039Sets1
import BinaryFixed8039Sets2
import BinaryFixed8039Sets3
import BinaryFixed8039Sets4
import BinaryFixed8039Sets5
import BinaryFixed8039Tree15

namespace FermatFixed8039Box
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual FermatFixedPool8039Large

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node214 {X : Finset ℕ} (c : Context X) (h : Bounds X set95 set224) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 17180131327∈X
  · exact node215 c (admitChoice h (req 17180131327 hp) (kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node216 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node212 {X : Finset ℕ} (c : Context X) (h : Bounds X set95 set225) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 16636960663∈X
  · exact node213 c (admitChoice h (req 16636960663 hp) (kill16636960663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node214 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node221 {X : Finset ℕ} (c : Context X) (h : Bounds X set116 set301) : goalBox X := by
  exact c.fail set116 h.lower 23636851167166580803669490617057224852587348312742951119272676816660338508300288 11818425584396621628740866919949520964868570193853605800211331202799925565683533 30 269 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node223 {X : Finset ℕ} (c : Context X) (h : Bounds X set120 set295) : goalBox X := by
  exact c.fail set120 h.lower 176105577520607550437794581158124007393570291107794361981893613178585088 88052788768006814457501727888776569632250605455654224435798551057259443 30 242 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node224 {X : Finset ℕ} (c : Context X) (h : Bounds X set103 set292) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node222 {X : Finset ℕ} (c : Context X) (h : Bounds X set103 set295) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 25288523647∈X
  · exact node223 c (admitChoice h (req 25288523647 hp) (kill25288523647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node224 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node220 {X : Finset ℕ} (c : Context X) (h : Bounds X set103 set301) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 17180131327∈X
  · exact node221 c (admitChoice h (req 17180131327 hp) (kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node222 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node227 {X : Finset ℕ} (c : Context X) (h : Bounds X set122 set300) : goalBox X := by
  exact c.fail set122 h.lower 378189618674665292858711849872915597641397573003887217908362829066565416132804608 189094809354234397823311331099898209192063762768085207041800441396853096665161601 30 273 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node228 {X : Finset ℕ} (c : Context X) (h : Bounds X set108 set293) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node226 {X : Finset ℕ} (c : Context X) (h : Bounds X set108 set300) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 25288523647∈X
  · exact node227 c (admitChoice h (req 25288523647 hp) (kill25288523647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node228 c (exclude h req hp (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node229 {X : Finset ℕ} (c : Context X) (h : Bounds X set76 set294) : goalBox X := by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem node225 {X : Finset ℕ} (c : Context X) (h : Bounds X set76 set300) : goalBox X := by
  have req:=forces c.law c.sub
  by_cases hp : 17180131327∈X
  · exact node226 c (admitChoice h (req 17180131327 hp) (kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact node229 c (exclude h req hp (by decide +kernel))
end FermatFixed8039Box
