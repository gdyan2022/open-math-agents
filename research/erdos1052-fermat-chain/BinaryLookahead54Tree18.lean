import BinaryFixed8039Clash3
import BinaryFixed8039Sets1
import BinaryFixed8039Sets2
import BinaryFixed8039Sets3
import BinaryLookahead54Tree17
import BinaryLookahead8039Window

/-! Finite comparison for a lower bound of 54 ordinary primes. -/
namespace FermatFixed8039FiftyFour
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest FermatFixedPool8039Large
open FermatFixed8039Box (forces support nonnegative)
open FermatFixed8039Look (Context)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n244 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set95 FermatFixed8039Box.set222) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n240 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set95 FermatFixed8039Box.set223) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 25288523647∈X
  · exact n241 c (admitChoice h (req 25288523647 hp) (FermatFixed8039Box.kill25288523647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n244 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n238 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set95 FermatFixed8039Box.set224) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 17180131327∈X
  · exact n239 c (admitChoice h (req 17180131327 hp) (FermatFixed8039Box.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n240 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n236 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set95 FermatFixed8039Box.set225) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 16636960663∈X
  · exact n237 c (admitChoice h (req 16636960663 hp) (FermatFixed8039Box.kill16636960663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n238 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n247 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set116 FermatFixed8039Box.set301) : False := by
  exact c.close FermatFixed8039Box.set116 FermatFixed8039Box.set301 h 25288523647 32 23636851167166580803669490617057224852587348312742951119272676816660338508300288 11818425584396621628740866919949520964868570193853605800211331202799925565683533 [464988440366,1058913652107] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n249 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set120 FermatFixed8039Box.set295) : False := by
  exact c.close FermatFixed8039Box.set120 FermatFixed8039Box.set295 h 34360131583 32 176105577520607550437794581158124007393570291107794361981893613178585088 88052788768006814457501727888776569632250605455654224435798551057259443 [365789288266,531016854267] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n250 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set103 FermatFixed8039Box.set292) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n248 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set103 FermatFixed8039Box.set295) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 25288523647∈X
  · exact n249 c (admitChoice h (req 25288523647 hp) (FermatFixed8039Box.kill25288523647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n250 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n246 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set103 FermatFixed8039Box.set301) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 17180131327∈X
  · exact n247 c (admitChoice h (req 17180131327 hp) (FermatFixed8039Box.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n248 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n253 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set122 FermatFixed8039Box.set300) : False := by
  exact c.close FermatFixed8039Box.set122 FermatFixed8039Box.set300 h 34360131583 32 378189618674665292858711849872915597641397573003887217908362829066565416132804608 189094809354234397823311331099898209192063762768085207041800441396853096665161601 [358012241352,514275959293] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n254 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set108 FermatFixed8039Box.set293) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem n252 {X : Finset ℕ} (c : Context 52 X) (h : Bounds X FermatFixed8039Box.set108 FermatFixed8039Box.set300) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 25288523647∈X
  · exact n253 c (admitChoice h (req 25288523647 hp) (FermatFixed8039Box.kill25288523647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n254 c (exclude h req hp (by decide +kernel))

end FermatFixed8039FiftyFour
