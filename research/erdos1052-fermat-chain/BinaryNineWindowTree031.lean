import BinaryNineWindowBoxes
import BinaryNineWindowSets00
import BinaryNineWindowSets01
import BinaryNineWindowSets02
import BinaryNineWindowSets05
import BinaryNineWindowSets06
import BinaryNineWindowTree030
import BinaryRank56Clash04
import BinaryRank56Clash05
import BinaryRank56Sets02
import BinaryRank56Sets15
import BinaryRank56Sets16

/-! Nine covering intervals for the small ordinary-prime selection. -/
namespace FermatNineWindowBoxes
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest FermatRank56Midwindow
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n461 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra90 extra236) : covered (X∩oldPool):=by
  exact False.elim (upper_fail h c.high (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n462 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra65 extra235) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n460 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra65 extra236) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact FermatNineWindowBoxes.n461 c (admitChoice h (req 34360786951 hp) (kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n462 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n463 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra38 extra217) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n459 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra38 extra238) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:34360131583∈X
  · exact FermatNineWindowBoxes.n460 c (admitChoice h (req 34360131583 hp) (kill34360131583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n463 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n464 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra14 extra237) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n458 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra14 extra238) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact FermatNineWindowBoxes.n459 c (admitChoice h (req 17180131327 hp) (kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n464 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n450 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra14 extra239) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:12644257663∈X
  · exact FermatNineWindowBoxes.n451 c (admitChoice h (req 12644257663 hp) (kill12644257663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n458 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n465 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra6 extra243) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n449 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra6 set633) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:5091590143∈X
  · exact FermatNineWindowBoxes.n450 c (admitChoice h (req 5091590143 hp) (kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n465 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n466 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set101 extra244) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n448 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set101 set633) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:4295032831∈X
  · exact FermatNineWindowBoxes.n449 c (admitChoice h (req 4295032831 hp) (kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n466 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n467 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set80 set639) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n447 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set80 set642) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:3161065447∈X
  · exact FermatNineWindowBoxes.n448 c (admitChoice h (req 3161065447 hp) (kill3161065447 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n467 c (exclude h req hp (by decide +kernel))
end FermatNineWindowBoxes
