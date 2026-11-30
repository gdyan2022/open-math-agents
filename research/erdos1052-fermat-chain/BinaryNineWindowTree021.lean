import BinaryNineWindowBoxes
import BinaryNineWindowTree020
import BinaryRank56Clash03
import BinaryRank56Clash04
import BinaryRank56Clash05
import BinaryRank56Sets00
import BinaryRank56Sets01
import BinaryRank56Sets02
import BinaryRank56Sets03
import BinaryRank56Sets04
import BinaryRank56Sets11
import BinaryRank56Sets16
import BinaryRank56Sets24
import BinaryRank56Sets25

/-! Nine covering intervals for the small ordinary-prime selection. -/
namespace FermatNineWindowBoxes
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest FermatRank56Midwindow
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n317 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set128 set477) : covered (X∩oldPool):=by
  exact False.elim (upper_fail h c.high (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n319 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set176 set475) : covered (X∩oldPool):=by
  exact box h ⟨5,by decide⟩ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n320 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set93 set474) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n318 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set93 set475) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:16636960663∈X
  · exact FermatNineWindowBoxes.n319 c (admitChoice h (req 16636960663 hp) (kill16636960663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n320 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n316 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set93 set477) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:4295032831∈X
  · exact FermatNineWindowBoxes.n317 c (admitChoice h (req 4295032831 hp) (kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n318 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n321 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set77 set476) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n315 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set77 set477) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:2147483647∈X
  · exact FermatNineWindowBoxes.n316 c (admitChoice h (req 2147483647 hp) (kill2147483647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n321 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n322 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set64 set669) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n314 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set64 set670) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:2079620083∈X
  · exact FermatNineWindowBoxes.n315 c (admitChoice h (req 2079620083 hp) (kill2079620083 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n322 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n323 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set54 set1007) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n313 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set54 set1008) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:1108813087∈X
  · exact FermatNineWindowBoxes.n314 c (admitChoice h (req 1108813087 hp) (kill1108813087 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n323 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n324 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set36 set996) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n312 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set36 set1008) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:1073758207∈X
  · exact FermatNineWindowBoxes.n313 c (admitChoice h (req 1073758207 hp) (kill1073758207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n324 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n142 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set36 set1015) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:536866807∈X
  · exact FermatNineWindowBoxes.n143 c (admitChoice h (req 536866807 hp) (kill536866807 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n312 c (exclude h req hp (by decide +kernel))
end FermatNineWindowBoxes
