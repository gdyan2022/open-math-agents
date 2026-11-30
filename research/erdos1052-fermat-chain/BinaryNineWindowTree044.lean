import BinaryNineWindowBoxes
import BinaryNineWindowTree042
import BinaryNineWindowTree043
import BinaryRank56Clash01
import BinaryRank56Clash02
import BinaryRank56Clash03
import BinaryRank56Sets00
import BinaryRank56Sets01
import BinaryRank56Sets14
import BinaryRank56Sets15
import BinaryRank56Sets19

/-! Nine covering intervals for the small ordinary-prime selection. -/
namespace FermatNineWindowBoxes
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest FermatRank56Midwindow
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n615 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set46 set575) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:1073758207∈X
  · exact FermatNineWindowBoxes.n616 c (admitChoice h (req 1073758207 hp) (kill1073758207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n633 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n613 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set46 set613) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:1073733343∈X
  · exact FermatNineWindowBoxes.n614 c (admitChoice h (req 1073733343 hp) (kill1073733343 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n615 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n634 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set40 set614) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n612 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set40 set615) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:395133181∈X
  · exact FermatNineWindowBoxes.n613 c (admitChoice h (req 395133181 hp) (kill395133181 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n634 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n635 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set32 set612) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n611 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set32 set615) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:197566591∈X
  · exact FermatNineWindowBoxes.n612 c (admitChoice h (req 197566591 hp) (kill197566591 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n635 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n636 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set20 set769) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n610 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set20 set770) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:116917561∈X
  · exact FermatNineWindowBoxes.n611 c (admitChoice h (req 116917561 hp) (kill116917561 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n636 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n490 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set20 set771) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:116916223∈X
  · exact FermatNineWindowBoxes.n491 c (admitChoice h (req 116916223 hp) (kill116916223 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n610 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n637 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set19 set772) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n489 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set19 set773) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:33554167∈X
  · exact FermatNineWindowBoxes.n490 c (admitChoice h (req 33554167 hp) (kill33554167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n637 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n638 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set16 set777) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n488 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set16 set778) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:16777183∈X
  · exact FermatNineWindowBoxes.n489 c (admitChoice h (req 16777183 hp) (kill16777183 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n638 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n639 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set13 set768) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
end FermatNineWindowBoxes
