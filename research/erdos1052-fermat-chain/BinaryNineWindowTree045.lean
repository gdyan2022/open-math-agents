import BinaryNineWindowBoxes
import BinaryNineWindowTree000
import BinaryNineWindowTree034
import BinaryNineWindowTree044
import BinaryRank56Clash00
import BinaryRank56Clash01
import BinaryRank56Sets00
import BinaryRank56Sets19
import BinaryRank56Sets21
import BinaryRank56Sets24
import BinaryRank56Sets25

/-! Nine covering intervals for the small ordinary-prime selection. -/
namespace FermatNineWindowBoxes
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest FermatRank56Midwindow
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n487 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set13 set778) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:12347911∈X
  · exact FermatNineWindowBoxes.n488 c (admitChoice h (req 12347911 hp) (kill12347911 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n639 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n640 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set9 set780) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n486 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set9 set781) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:4194271∈X
  · exact FermatNineWindowBoxes.n487 c (admitChoice h (req 4194271 hp) (kill4194271 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n640 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n18 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set9 set1026) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:3086977∈X
  · exact FermatNineWindowBoxes.n19 c (admitChoice h (req 3086977 hp) (kill3086977 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n486 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n16 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set9 set1027) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:1048573∈X
  · exact FermatNineWindowBoxes.n17 c (admitChoice h (req 1048573 hp) (kill1048573 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n18 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n14 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set9 set1028) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:1015423∈X
  · exact FermatNineWindowBoxes.n15 c (admitChoice h (req 1015423 hp) (kill1015423 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n16 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n641 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set7 set982) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n13 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set7 set1028) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:524287∈X
  · exact FermatNineWindowBoxes.n14 c (admitChoice h (req 524287 hp) (kill524287 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n641 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n642 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set5 set871) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n12 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set5 set1028) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:262147∈X
  · exact FermatNineWindowBoxes.n13 c (admitChoice h (req 262147 hp) (kill262147 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n642 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n643 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set2 set1029) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n11 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set2 set1031) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:155383∈X
  · exact FermatNineWindowBoxes.n12 c (admitChoice h (req 155383 hp) (kill155383 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n643 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n644 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set0 set1030) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n10 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set0 set1031) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:131071∈X
  · exact FermatNineWindowBoxes.n11 c (admitChoice h (req 131071 hp) (kill131071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n644 c (exclude h req hp (by decide +kernel))
end FermatNineWindowBoxes
