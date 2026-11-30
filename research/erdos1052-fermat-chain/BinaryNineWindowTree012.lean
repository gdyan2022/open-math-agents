import BinaryNineWindowBoxes
import BinaryNineWindowSets02
import BinaryNineWindowSets05
import BinaryNineWindowTree011
import BinaryRank56Clash05
import BinaryRank56Clash06
import BinaryRank56Clash07
import BinaryRank56Sets03
import BinaryRank56Sets05
import BinaryRank56Sets06
import BinaryRank56Sets07
import BinaryRank56Sets13
import BinaryRank56Sets16
import BinaryRank56Sets18
import BinaryRank56Sets21
import BinaryRank56Sets23

/-! Nine covering intervals for the small ordinary-prime selection. -/
namespace FermatNineWindowBoxes
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest FermatRank56Midwindow
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n196 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set219 set676) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n197 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set159 set748) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n195 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set159 set751) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:33273350167∈X
  · exact FermatNineWindowBoxes.n196 c (admitChoice h (req 33273350167 hp) (kill33273350167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n197 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n187 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set159 set753) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:25288523647∈X
  · exact FermatNineWindowBoxes.n188 c (admitChoice h (req 25288523647 hp) (kill25288523647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n195 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n177 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set159 set754) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact FermatNineWindowBoxes.n178 c (admitChoice h (req 17180131327 hp) (kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n187 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n202 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set240 set852) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n203 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set227 set957) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n201 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set227 set958) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:34360131583∈X
  · exact FermatNineWindowBoxes.n202 c (admitChoice h (req 34360131583 hp) (kill34360131583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n203 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n209 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra101 extra222) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n210 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set292 extra224) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n208 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set292 set533) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:404616347647∈X
  · exact FermatNineWindowBoxes.n209 c (admitChoice h (req 404616347647 hp) (kill404616347647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n210 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n211 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set277 set869) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n207 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set277 set870) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:59860992511∈X
  · exact FermatNineWindowBoxes.n208 c (admitChoice h (req 59860992511 hp) (kill59860992511 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n211 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n212 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set263 set864) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
end FermatNineWindowBoxes
