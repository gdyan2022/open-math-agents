import BinaryNineWindowBoxes
import BinaryNineWindowSets00
import BinaryNineWindowSets01
import BinaryNineWindowSets02
import BinaryNineWindowSets03
import BinaryNineWindowSets04
import BinaryNineWindowTree024
import BinaryNineWindowTree025
import BinaryRank56Clash04
import BinaryRank56Clash05
import BinaryRank56Sets03
import BinaryRank56Sets12

/-! Nine covering intervals for the small ordinary-prime selection. -/
namespace FermatNineWindowBoxes
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest FermatRank56Midwindow
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n369 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set124 set491) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:12644257663∈X
  · exact FermatNineWindowBoxes.n370 c (admitChoice h (req 12644257663 hp) (kill12644257663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n379 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n367 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set124 set494) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:5091590143∈X
  · exact FermatNineWindowBoxes.n368 c (admitChoice h (req 5091590143 hp) (kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n369 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n392 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra50 extra164) : covered (X∩oldPool):=by
  exact False.elim (upper_fail h c.high (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n394 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra60 extra134) : covered (X∩oldPool):=by
  exact False.elim (upper_fail h c.high (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n396 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra77 extra127) : covered (X∩oldPool):=by
  exact False.elim (upper_fail h c.high (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n397 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra30 extra125) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n395 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra30 extra127) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact FermatNineWindowBoxes.n396 c (admitChoice h (req 34360786951 hp) (kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n397 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n393 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra30 extra162) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:34360131583∈X
  · exact FermatNineWindowBoxes.n394 c (admitChoice h (req 34360131583 hp) (kill34360131583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n395 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n391 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra30 extra164) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact FermatNineWindowBoxes.n392 c (admitChoice h (req 17180131327 hp) (kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n393 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n400 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra66 extra136) : covered (X∩oldPool):=by
  exact False.elim (upper_fail h c.high (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n402 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra81 extra128) : covered (X∩oldPool):=by
  exact False.elim (upper_fail h c.high (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n403 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra41 extra126) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n401 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra41 extra128) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact FermatNineWindowBoxes.n402 c (admitChoice h (req 34360786951 hp) (kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n403 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n399 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra41 extra163) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:34360131583∈X
  · exact FermatNineWindowBoxes.n400 c (admitChoice h (req 34360131583 hp) (kill34360131583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n401 c (exclude h req hp (by decide +kernel))
end FermatNineWindowBoxes
