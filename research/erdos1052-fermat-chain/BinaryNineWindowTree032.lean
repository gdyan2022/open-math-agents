import BinaryNineWindowBoxes
import BinaryNineWindowTree023
import BinaryNineWindowTree030
import BinaryNineWindowTree031
import BinaryRank56Clash02
import BinaryRank56Clash03
import BinaryRank56Sets00
import BinaryRank56Sets01
import BinaryRank56Sets15
import BinaryRank56Sets16

/-! Nine covering intervals for the small ordinary-prime selection. -/
namespace FermatNineWindowBoxes
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest FermatRank56Midwindow
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n468 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set50 set640) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n446 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set50 set642) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:2147483647∈X
  · exact FermatNineWindowBoxes.n447 c (admitChoice h (req 2147483647 hp) (kill2147483647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n468 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n348 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set50 set644) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:2079620083∈X
  · exact FermatNineWindowBoxes.n349 c (admitChoice h (req 2079620083 hp) (kill2079620083 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n446 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n346 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set50 set645) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:1073758207∈X
  · exact FermatNineWindowBoxes.n347 c (admitChoice h (req 1073758207 hp) (kill1073758207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n348 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n469 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set45 set648) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n345 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set45 set649) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:536866807∈X
  · exact FermatNineWindowBoxes.n346 c (admitChoice h (req 536866807 hp) (kill536866807 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n469 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n470 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set39 set647) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n344 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set39 set650) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:395133181∈X
  · exact FermatNineWindowBoxes.n345 c (admitChoice h (req 395133181 hp) (kill395133181 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n470 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n471 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set31 set646) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n343 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set31 set650) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:197566591∈X
  · exact FermatNineWindowBoxes.n344 c (admitChoice h (req 197566591 hp) (kill197566591 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n471 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n476 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set51 set600) : covered (X∩oldPool):=by
  exact box h ⟨7,by decide⟩ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n477 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set47 set601) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n475 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set47 set603) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:536866807∈X
  · exact FermatNineWindowBoxes.n476 c (admitChoice h (req 536866807 hp) (kill536866807 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n477 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n478 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set42 set604) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
end FermatNineWindowBoxes
