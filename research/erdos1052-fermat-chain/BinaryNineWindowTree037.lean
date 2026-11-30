import BinaryNineWindowBoxes
import BinaryNineWindowSets00
import BinaryNineWindowSets01
import BinaryNineWindowSets02
import BinaryNineWindowSets03
import BinaryNineWindowSets04
import BinaryNineWindowSets05
import BinaryNineWindowTree035
import BinaryNineWindowTree036
import BinaryRank56Clash04
import BinaryRank56Clash05
import BinaryRank56Clash06
import BinaryRank56Sets12

/-! Nine covering intervals for the small ordinary-prime selection. -/
namespace FermatNineWindowBoxes
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest FermatRank56Midwindow
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n545 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra71 extra186) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n533 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra71 extra200) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:325865498407∈X
  · exact FermatNineWindowBoxes.n534 c (admitChoice h (req 325865498407 hp) (kill325865498407 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n545 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n546 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra5 extra199) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n532 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra5 extra200) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact FermatNineWindowBoxes.n533 c (admitChoice h (req 34360786951 hp) (kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n546 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n528 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra5 extra203) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:34360131583∈X
  · exact FermatNineWindowBoxes.n529 c (admitChoice h (req 34360131583 hp) (kill34360131583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n532 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n526 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra5 extra204) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact FermatNineWindowBoxes.n527 c (admitChoice h (req 17180131327 hp) (kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n528 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n524 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra5 extra206) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:16636960663∈X
  · exact FermatNineWindowBoxes.n525 c (admitChoice h (req 16636960663 hp) (kill16636960663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n526 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n522 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra5 set498) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:5091590143∈X
  · exact FermatNineWindowBoxes.n523 c (admitChoice h (req 5091590143 hp) (kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n524 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n550 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra47 extra154) : covered (X∩oldPool):=by
  exact False.elim (upper_fail h c.high (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n552 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra58 extra147) : covered (X∩oldPool):=by
  exact False.elim (upper_fail h c.high (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n554 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra75 extra118) : covered (X∩oldPool):=by
  exact False.elim (upper_fail h c.high (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n555 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra25 extra116) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n553 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra25 extra118) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact FermatNineWindowBoxes.n554 c (admitChoice h (req 34360786951 hp) (kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n555 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n551 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra25 extra152) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:34360131583∈X
  · exact FermatNineWindowBoxes.n552 c (admitChoice h (req 34360131583 hp) (kill34360131583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n553 c (exclude h req hp (by decide +kernel))
end FermatNineWindowBoxes
