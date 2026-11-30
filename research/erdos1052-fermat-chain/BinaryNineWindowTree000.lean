import BinaryNineWindowBoxes
import BinaryRank56Clash00
import BinaryRank56Sets00
import BinaryRank56Sets19
import BinaryRank56Sets22
import BinaryRank56Sets24
import BinaryRank56Sets25

/-! Nine covering intervals for the small ordinary-prime selection. -/
namespace FermatNineWindowBoxes
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest FermatRank56Midwindow
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set3 set1036) : covered (X∩oldPool):=by
  exact False.elim (upper_fail h c.high (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set4 set1032) : covered (X∩oldPool):=by
  exact False.elim (upper_fail h c.high (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set8 set1034) : covered (X∩oldPool):=by
  exact False.elim (upper_fail h c.high (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set6 set1033) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set6 set1034) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:524287∈X
  · exact FermatNineWindowBoxes.n7 c (admitChoice h (req 524287 hp) (kill524287 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n8 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n9 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set1 set884) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set1 set1034) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:262147∈X
  · exact FermatNineWindowBoxes.n6 c (admitChoice h (req 262147 hp) (kill262147 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n9 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set1 set1035) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:155383∈X
  · exact FermatNineWindowBoxes.n4 c (admitChoice h (req 155383 hp) (kill155383 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n5 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set1 set1036) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:131071∈X
  · exact FermatNineWindowBoxes.n2 c (admitChoice h (req 131071 hp) (kill131071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n3 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n15 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set10 set981) : covered (X∩oldPool):=by
  exact False.elim (upper_fail h c.high (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n17 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set11 set984) : covered (X∩oldPool):=by
  exact False.elim (upper_fail h c.high (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n20 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set14 set1021) : covered (X∩oldPool):=by
  exact False.elim (upper_fail h c.high (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n23 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set18 set983) : covered (X∩oldPool):=by
  exact False.elim (upper_fail h c.high (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n26 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set24 set776) : covered (X∩oldPool):=by
  exact False.elim (upper_fail h c.high (by decide +kernel))
end FermatNineWindowBoxes
