import BinaryNineWindowBoxes
import BinaryNineWindowSets00
import BinaryNineWindowSets01
import BinaryNineWindowSets03
import BinaryNineWindowSets04
import BinaryNineWindowSets05
import BinaryNineWindowTree035
import BinaryNineWindowTree038
import BinaryRank56Clash03
import BinaryRank56Clash04
import BinaryRank56Clash05
import BinaryRank56Sets01
import BinaryRank56Sets12

/-! Nine covering intervals for the small ordinary-prime selection. -/
namespace FermatNineWindowBoxes
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest FermatRank56Midwindow
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n569 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra69 extra149) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact FermatNineWindowBoxes.n570 c (admitChoice h (req 34360786951 hp) (kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n571 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n572 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra48 extra129) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n568 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra48 extra167) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:34360131583∈X
  · exact FermatNineWindowBoxes.n569 c (admitChoice h (req 34360131583 hp) (kill34360131583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n572 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n573 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra26 extra165) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n567 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra26 extra167) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact FermatNineWindowBoxes.n568 c (admitChoice h (req 17180131327 hp) (kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n573 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n574 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra11 extra166) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n566 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra11 extra167) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:16636960663∈X
  · exact FermatNineWindowBoxes.n567 c (admitChoice h (req 16636960663 hp) (kill16636960663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n574 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n575 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra3 extra211) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n565 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra3 set502) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:5091590143∈X
  · exact FermatNineWindowBoxes.n566 c (admitChoice h (req 5091590143 hp) (kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n575 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n576 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set74 extra212) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n564 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set74 set502) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:4295032831∈X
  · exact FermatNineWindowBoxes.n565 c (admitChoice h (req 4295032831 hp) (kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n576 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n520 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set74 set504) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:3161065447∈X
  · exact FermatNineWindowBoxes.n521 c (admitChoice h (req 3161065447 hp) (kill3161065447 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n564 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n496 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set74 set505) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:2147483647∈X
  · exact FermatNineWindowBoxes.n497 c (admitChoice h (req 2147483647 hp) (kill2147483647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n520 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n581 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra15 extra234) : covered (X∩oldPool):=by
  exact False.elim (upper_fail h c.high (by decide +kernel))
end FermatNineWindowBoxes
