import BinaryNineWindowBoxes
import BinaryNineWindowTree010
import BinaryRank56Clash05
import BinaryRank56Clash06
import BinaryRank56Sets04
import BinaryRank56Sets05
import BinaryRank56Sets06
import BinaryRank56Sets11
import BinaryRank56Sets16
import BinaryRank56Sets18

/-! Nine covering intervals for the small ordinary-prime selection. -/
namespace FermatNineWindowBoxes
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest FermatRank56Midwindow
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n183 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set248 set749) : covered (X∩oldPool):=by
  exact False.elim (upper_fail h c.high (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n185 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set270 set465) : covered (X∩oldPool):=by
  exact False.elim (upper_fail h c.high (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n186 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set192 set739) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n184 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set192 set746) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:39444906847∈X
  · exact FermatNineWindowBoxes.n185 c (admitChoice h (req 39444906847 hp) (kill39444906847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n186 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n182 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set192 set749) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact FermatNineWindowBoxes.n183 c (admitChoice h (req 34360786951 hp) (kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n184 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n180 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set192 set752) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:33273350167∈X
  · exact FermatNineWindowBoxes.n181 c (admitChoice h (req 33273350167 hp) (kill33273350167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n182 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n178 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set192 set754) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:25288523647∈X
  · exact FermatNineWindowBoxes.n179 c (admitChoice h (req 25288523647 hp) (kill25288523647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n180 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n189 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set226 set678) : covered (X∩oldPool):=by
  exact False.elim (upper_fail h c.high (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n191 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set252 set750) : covered (X∩oldPool):=by
  exact box h ⟨1,by decide⟩ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n193 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set271 set466) : covered (X∩oldPool):=by
  exact box h ⟨2,by decide⟩ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n194 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set204 set740) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n192 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set204 set747) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:39444906847∈X
  · exact FermatNineWindowBoxes.n193 c (admitChoice h (req 39444906847 hp) (kill39444906847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n194 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n190 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set204 set750) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact FermatNineWindowBoxes.n191 c (admitChoice h (req 34360786951 hp) (kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n192 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n188 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set204 set753) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:33273350167∈X
  · exact FermatNineWindowBoxes.n189 c (admitChoice h (req 33273350167 hp) (kill33273350167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n190 c (exclude h req hp (by decide +kernel))
end FermatNineWindowBoxes
