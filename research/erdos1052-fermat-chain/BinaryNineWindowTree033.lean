import BinaryNineWindowBoxes
import BinaryNineWindowTree032
import BinaryRank56Clash01
import BinaryRank56Clash02
import BinaryRank56Sets00
import BinaryRank56Sets01
import BinaryRank56Sets15
import BinaryRank56Sets16
import BinaryRank56Sets19
import BinaryRank56Sets21
import BinaryRank56Sets22

/-! Nine covering intervals for the small ordinary-prime selection. -/
namespace FermatNineWindowBoxes
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest FermatRank56Midwindow
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n474 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set42 set605) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:395133181∈X
  · exact FermatNineWindowBoxes.n475 c (admitChoice h (req 395133181 hp) (kill395133181 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n478 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n479 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set35 set602) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n473 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set35 set605) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:197566591∈X
  · exact FermatNineWindowBoxes.n474 c (admitChoice h (req 197566591 hp) (kill197566591 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n479 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n480 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set25 set765) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n472 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set25 set766) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:116917561∈X
  · exact FermatNineWindowBoxes.n473 c (admitChoice h (req 116917561 hp) (kill116917561 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n480 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n342 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set25 set767) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:116916223∈X
  · exact FermatNineWindowBoxes.n343 c (admitChoice h (req 116916223 hp) (kill116916223 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n472 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n482 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set29 set661) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n483 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set22 set877) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n481 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set22 set878) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:116916223∈X
  · exact FermatNineWindowBoxes.n482 c (admitChoice h (req 116916223 hp) (kill116916223 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n483 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n341 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set22 set879) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:98783263∈X
  · exact FermatNineWindowBoxes.n342 c (admitChoice h (req 98783263 hp) (kill98783263 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n481 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n484 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set17 set880) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n340 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set17 set881) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:67108351∈X
  · exact FermatNineWindowBoxes.n341 c (admitChoice h (req 67108351 hp) (kill67108351 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n484 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n485 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set12 set882) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n339 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set12 set883) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:16777183∈X
  · exact FermatNineWindowBoxes.n340 c (admitChoice h (req 16777183 hp) (kill16777183 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n485 c (exclude h req hp (by decide +kernel))
end FermatNineWindowBoxes
