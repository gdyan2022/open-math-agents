import BinaryNineWindowBoxes
import BinaryNineWindowSets02
import BinaryNineWindowSets03
import BinaryNineWindowTree000
import BinaryNineWindowTree022
import BinaryRank56Clash01
import BinaryRank56Clash02
import BinaryRank56Sets00
import BinaryRank56Sets01
import BinaryRank56Sets03
import BinaryRank56Sets04
import BinaryRank56Sets10
import BinaryRank56Sets12
import BinaryRank56Sets16
import BinaryRank56Sets19
import BinaryRank56Sets25

/-! Nine covering intervals for the small ordinary-prime selection. -/
namespace FermatNineWindowBoxes
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest FermatRank56Midwindow
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n327 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set23 set779) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:116916223∈X
  · exact FermatNineWindowBoxes.n328 c (admitChoice h (req 116916223 hp) (kill116916223 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n331 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n337 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set26 set675) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n338 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set15 set1018) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n336 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set15 set1022) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:116916223∈X
  · exact FermatNineWindowBoxes.n337 c (admitChoice h (req 116916223 hp) (kill116916223 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n338 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n326 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set15 set1023) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:98783263∈X
  · exact FermatNineWindowBoxes.n327 c (admitChoice h (req 98783263 hp) (kill98783263 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n336 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n24 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set15 set1024) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:67108351∈X
  · exact FermatNineWindowBoxes.n25 c (admitChoice h (req 67108351 hp) (kill67108351 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n326 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n22 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set15 set1025) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:16777183∈X
  · exact FermatNineWindowBoxes.n23 c (admitChoice h (req 16777183 hp) (kill16777183 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n24 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n347 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set58 set645) : covered (X∩oldPool):=by
  exact box h ⟨6,by decide⟩ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n352 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set132 set489) : covered (X∩oldPool):=by
  exact False.elim (upper_fail h c.high (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n354 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set148 set414) : covered (X∩oldPool):=by
  exact False.elim (upper_fail h c.high (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n356 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set170 set482) : covered (X∩oldPool):=by
  exact False.elim (upper_fail h c.high (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n358 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set177 set485) : covered (X∩oldPool):=by
  exact False.elim (upper_fail h c.high (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n360 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set187 set484) : covered (X∩oldPool):=by
  exact False.elim (upper_fail h c.high (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n363 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra84 extra143) : covered (X∩oldPool):=by
  exact False.elim (upper_fail h c.high (by decide +kernel))
end FermatNineWindowBoxes
