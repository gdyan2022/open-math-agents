import BinaryNineWindowBoxes
import BinaryNineWindowTree010
import BinaryNineWindowTree012
import BinaryRank56Clash04
import BinaryRank56Clash05
import BinaryRank56Clash06
import BinaryRank56Sets01
import BinaryRank56Sets04
import BinaryRank56Sets05
import BinaryRank56Sets06
import BinaryRank56Sets21
import BinaryRank56Sets23
import BinaryRank56Sets24
import BinaryRank56Sets25

/-! Nine covering intervals for the small ordinary-prime selection. -/
namespace FermatNineWindowBoxes
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest FermatRank56Midwindow
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n206 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set263 set875) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:39444906847∈X
  · exact FermatNineWindowBoxes.n207 c (admitChoice h (req 39444906847 hp) (kill39444906847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n212 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n213 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set235 set874) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n205 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set235 set875) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact FermatNineWindowBoxes.n206 c (admitChoice h (req 34360786951 hp) (kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n213 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n214 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set208 set962) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n204 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set208 set970) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:34360131583∈X
  · exact FermatNineWindowBoxes.n205 c (admitChoice h (req 34360131583 hp) (kill34360131583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n214 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n200 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set208 set972) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:33273350167∈X
  · exact FermatNineWindowBoxes.n201 c (admitChoice h (req 33273350167 hp) (kill33273350167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n204 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n216 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set221 set956) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n217 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set182 set968) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n215 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set182 set969) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:33273350167∈X
  · exact FermatNineWindowBoxes.n216 c (admitChoice h (req 33273350167 hp) (kill33273350167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n217 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n199 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set182 set972) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:25288523647∈X
  · exact FermatNineWindowBoxes.n200 c (admitChoice h (req 25288523647 hp) (kill25288523647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n215 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n218 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set57 set971) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n198 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set57 set972) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact FermatNineWindowBoxes.n199 c (admitChoice h (req 17180131327 hp) (kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n218 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n176 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set57 set1009) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:7482723967∈X
  · exact FermatNineWindowBoxes.n177 c (admitChoice h (req 7482723967 hp) (kill7482723967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n198 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n152 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set57 set1010) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:5091590143∈X
  · exact FermatNineWindowBoxes.n153 c (admitChoice h (req 5091590143 hp) (kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n176 c (exclude h req hp (by decide +kernel))
end FermatNineWindowBoxes
