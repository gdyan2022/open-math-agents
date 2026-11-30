import BinaryNineWindowBoxes
import BinaryRank56Sets00
import BinaryRank56Sets01
import BinaryRank56Sets03
import BinaryRank56Sets04
import BinaryRank56Sets05
import BinaryRank56Sets06
import BinaryRank56Sets11
import BinaryRank56Sets15
import BinaryRank56Sets16
import BinaryRank56Sets17
import BinaryRank56Sets18
import BinaryRank56Sets19
import BinaryRank56Sets23
import BinaryRank56Sets24
import BinaryRank56Sets25

/-! Nine covering intervals for the small ordinary-prime selection. -/
namespace FermatNineWindowBoxes
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest FermatRank56Midwindow
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n28 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set28 set673) : covered (X∩oldPool):=by
  exact False.elim (upper_fail h c.high (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n30 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set33 set616) : covered (X∩oldPool):=by
  exact False.elim (upper_fail h c.high (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n34 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set49 set1005) : covered (X∩oldPool):=by
  exact False.elim (upper_fail h c.high (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n36 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set55 set1004) : covered (X∩oldPool):=by
  exact False.elim (upper_fail h c.high (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n38 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set62 set671) : covered (X∩oldPool):=by
  exact False.elim (upper_fail h c.high (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n40 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set66 set973) : covered (X∩oldPool):=by
  exact False.elim (upper_fail h c.high (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n42 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set78 set993) : covered (X∩oldPool):=by
  exact False.elim (upper_fail h c.high (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n45 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set129 set987) : covered (X∩oldPool):=by
  exact False.elim (upper_fail h c.high (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n47 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set145 set924) : covered (X∩oldPool):=by
  exact False.elim (upper_fail h c.high (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n50 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set194 set763) : covered (X∩oldPool):=by
  exact False.elim (upper_fail h c.high (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n52 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set220 set681) : covered (X∩oldPool):=by
  exact False.elim (upper_fail h c.high (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n54 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set243 set759) : covered (X∩oldPool):=by
  exact False.elim (upper_fail h c.high (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n56 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set267 set470) : covered (X∩oldPool):=by
  exact False.elim (upper_fail h c.high (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n57 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set161 set755) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
end FermatNineWindowBoxes
