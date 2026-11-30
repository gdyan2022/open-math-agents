import BinaryNineWindowBoxes
import BinaryNineWindowSets00
import BinaryNineWindowSets01
import BinaryNineWindowSets02
import BinaryNineWindowSets03
import BinaryNineWindowSets04
import BinaryNineWindowTree028
import BinaryRank56Clash04
import BinaryRank56Clash05

/-! Nine covering intervals for the small ordinary-prime selection. -/
namespace FermatNineWindowBoxes
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest FermatRank56Midwindow
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n434 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra76 extra123) : covered (X∩oldPool):=by
  exact False.elim (upper_fail h c.high (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n435 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra27 extra121) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n433 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra27 extra123) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact FermatNineWindowBoxes.n434 c (admitChoice h (req 34360786951 hp) (kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n435 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n431 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra27 extra157) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:34360131583∈X
  · exact FermatNineWindowBoxes.n432 c (admitChoice h (req 34360131583 hp) (kill34360131583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n433 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n429 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra27 extra159) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact FermatNineWindowBoxes.n430 c (admitChoice h (req 17180131327 hp) (kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n431 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n438 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra64 extra135) : covered (X∩oldPool):=by
  exact False.elim (upper_fail h c.high (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n440 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra80 extra124) : covered (X∩oldPool):=by
  exact False.elim (upper_fail h c.high (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n441 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra37 extra122) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n439 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra37 extra124) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact FermatNineWindowBoxes.n440 c (admitChoice h (req 34360786951 hp) (kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n441 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n437 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra37 extra158) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:34360131583∈X
  · exact FermatNineWindowBoxes.n438 c (admitChoice h (req 34360131583 hp) (kill34360131583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n439 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n442 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra12 extra156) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n436 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra12 extra158) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact FermatNineWindowBoxes.n437 c (admitChoice h (req 17180131327 hp) (kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n442 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n428 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra12 extra159) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:16636960663∈X
  · exact FermatNineWindowBoxes.n429 c (admitChoice h (req 16636960663 hp) (kill16636960663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n436 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n418 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra12 extra160) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:12644257663∈X
  · exact FermatNineWindowBoxes.n419 c (admitChoice h (req 12644257663 hp) (kill12644257663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n428 c (exclude h req hp (by decide +kernel))
end FermatNineWindowBoxes
