import BinaryNineWindowBoxes
import BinaryNineWindowTree014
import BinaryNineWindowTree019
import BinaryRank56Clash03
import BinaryRank56Clash04
import BinaryRank56Clash05
import BinaryRank56Sets01
import BinaryRank56Sets03
import BinaryRank56Sets04
import BinaryRank56Sets13
import BinaryRank56Sets23
import BinaryRank56Sets24
import BinaryRank56Sets25

/-! Nine covering intervals for the small ordinary-prime selection. -/
namespace FermatNineWindowBoxes
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest FermatRank56Midwindow
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n296 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set197 set526) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:25288523647∈X
  · exact FermatNineWindowBoxes.n297 c (admitChoice h (req 25288523647 hp) (kill25288523647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n302 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n307 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set167 set524) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n295 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set167 set526) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact FermatNineWindowBoxes.n296 c (admitChoice h (req 17180131327 hp) (kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n307 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n308 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set156 set923) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n294 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set156 set927) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:7482723967∈X
  · exact FermatNineWindowBoxes.n295 c (admitChoice h (req 7482723967 hp) (kill7482723967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n308 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n309 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set122 set998) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n293 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set122 set1000) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:5091590143∈X
  · exact FermatNineWindowBoxes.n294 c (admitChoice h (req 5091590143 hp) (kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n309 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n310 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set79 set999) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n292 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set79 set1000) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:4295032831∈X
  · exact FermatNineWindowBoxes.n293 c (admitChoice h (req 4295032831 hp) (kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n310 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n311 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set48 set997) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n291 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set48 set1000) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:2147483647∈X
  · exact FermatNineWindowBoxes.n292 c (admitChoice h (req 2147483647 hp) (kill2147483647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n311 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n227 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set48 set1001) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:2079620083∈X
  · exact FermatNineWindowBoxes.n228 c (admitChoice h (req 2079620083 hp) (kill2079620083 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n291 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n219 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set48 set1002) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:1108813087∈X
  · exact FermatNineWindowBoxes.n220 c (admitChoice h (req 1108813087 hp) (kill1108813087 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n227 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n143 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set48 set1014) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:1073758207∈X
  · exact FermatNineWindowBoxes.n144 c (admitChoice h (req 1073758207 hp) (kill1073758207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n219 c (exclude h req hp (by decide +kernel))
end FermatNineWindowBoxes
