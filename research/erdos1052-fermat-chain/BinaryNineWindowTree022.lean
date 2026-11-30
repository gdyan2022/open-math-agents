import BinaryNineWindowBoxes
import BinaryNineWindowTree000
import BinaryNineWindowTree001
import BinaryNineWindowTree008
import BinaryNineWindowTree021
import BinaryRank56Clash02
import BinaryRank56Sets00
import BinaryRank56Sets01
import BinaryRank56Sets15
import BinaryRank56Sets16
import BinaryRank56Sets19
import BinaryRank56Sets25

/-! Nine covering intervals for the small ordinary-prime selection. -/
namespace FermatNineWindowBoxes
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest FermatRank56Midwindow
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n32 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set36 set1016) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:395133181∈X
  · exact FermatNineWindowBoxes.n33 c (admitChoice h (req 395133181 hp) (kill395133181 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n142 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n325 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set21 set1003) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n31 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set21 set1016) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:197566591∈X
  · exact FermatNineWindowBoxes.n32 c (admitChoice h (req 197566591 hp) (kill197566591 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n325 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n29 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set21 set1017) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:116917561∈X
  · exact FermatNineWindowBoxes.n30 c (admitChoice h (req 116917561 hp) (kill116917561 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n31 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n27 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set21 set1019) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:116916223∈X
  · exact FermatNineWindowBoxes.n28 c (admitChoice h (req 116916223 hp) (kill116916223 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n29 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n25 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set21 set1020) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:98783263∈X
  · exact FermatNineWindowBoxes.n26 c (admitChoice h (req 98783263 hp) (kill98783263 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n27 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n329 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set38 set674) : covered (X∩oldPool):=by
  exact False.elim (upper_fail h c.high (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n330 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set30 set672) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n328 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set30 set674) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:197566591∈X
  · exact FermatNineWindowBoxes.n329 c (admitChoice h (req 197566591 hp) (kill197566591 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n330 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n333 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set41 set617) : covered (X∩oldPool):=by
  exact False.elim (upper_fail h c.high (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n334 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set34 set606) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n332 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set34 set617) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:197566591∈X
  · exact FermatNineWindowBoxes.n333 c (admitChoice h (req 197566591 hp) (kill197566591 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n334 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n335 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set23 set774) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n331 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set23 set775) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:116917561∈X
  · exact FermatNineWindowBoxes.n332 c (admitChoice h (req 116917561 hp) (kill116917561 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n335 c (exclude h req hp (by decide +kernel))
end FermatNineWindowBoxes
