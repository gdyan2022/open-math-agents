import BinaryNineWindowBoxes
import BinaryNineWindowTree001
import BinaryNineWindowTree004
import BinaryNineWindowTree007
import BinaryRank56Clash03
import BinaryRank56Clash04
import BinaryRank56Sets01
import BinaryRank56Sets02
import BinaryRank56Sets03
import BinaryRank56Sets04
import BinaryRank56Sets13
import BinaryRank56Sets16
import BinaryRank56Sets23
import BinaryRank56Sets24
import BinaryRank56Sets25

/-! Nine covering intervals for the small ordinary-prime selection. -/
namespace FermatNineWindowBoxes
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest FermatRank56Midwindow
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n88 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set116 set991) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:5091590143∈X
  · exact FermatNineWindowBoxes.n89 c (admitChoice h (req 5091590143 hp) (kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n124 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n139 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set163 set527) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n140 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set136 set921) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n138 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set136 set925) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:7482723967∈X
  · exact FermatNineWindowBoxes.n139 c (admitChoice h (req 7482723967 hp) (kill7482723967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n140 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n141 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set43 set988) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n137 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set43 set990) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:5091590143∈X
  · exact FermatNineWindowBoxes.n138 c (admitChoice h (req 5091590143 hp) (kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n141 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n87 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set43 set991) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:4295032831∈X
  · exact FermatNineWindowBoxes.n88 c (admitChoice h (req 4295032831 hp) (kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n137 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n43 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set43 set992) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:3161065447∈X
  · exact FermatNineWindowBoxes.n44 c (admitChoice h (req 3161065447 hp) (kill3161065447 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n87 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n41 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set43 set993) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:2147483647∈X
  · exact FermatNineWindowBoxes.n42 c (admitChoice h (req 2147483647 hp) (kill2147483647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n43 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n39 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set43 set994) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:2079620083∈X
  · exact FermatNineWindowBoxes.n40 c (admitChoice h (req 2079620083 hp) (kill2079620083 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n41 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n37 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set43 set995) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:1108813087∈X
  · exact FermatNineWindowBoxes.n38 c (admitChoice h (req 1108813087 hp) (kill1108813087 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n39 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n35 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set43 set1004) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:1073758207∈X
  · exact FermatNineWindowBoxes.n36 c (admitChoice h (req 1073758207 hp) (kill1073758207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n37 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n33 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set43 set1006) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:536866807∈X
  · exact FermatNineWindowBoxes.n34 c (admitChoice h (req 536866807 hp) (kill536866807 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n35 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n145 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set65 set668) : covered (X∩oldPool):=by
  exact False.elim (upper_fail h c.high (by decide +kernel))
end FermatNineWindowBoxes
