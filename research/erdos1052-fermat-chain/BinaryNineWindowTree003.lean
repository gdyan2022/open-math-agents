import BinaryNineWindowBoxes
import BinaryNineWindowTree002
import BinaryRank56Clash05
import BinaryRank56Clash06
import BinaryRank56Sets04
import BinaryRank56Sets05
import BinaryRank56Sets06
import BinaryRank56Sets07
import BinaryRank56Sets13
import BinaryRank56Sets21
import BinaryRank56Sets23
import BinaryRank56Sets24

/-! Nine covering intervals for the small ordinary-prime selection. -/
namespace FermatNineWindowBoxes
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest FermatRank56Midwindow
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n71 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set260 set860) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:59860992511∈X
  · exact FermatNineWindowBoxes.n72 c (admitChoice h (req 59860992511 hp) (kill59860992511 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n73 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n65 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set260 set873) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:39444906847∈X
  · exact FermatNineWindowBoxes.n66 c (admitChoice h (req 39444906847 hp) (kill39444906847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n71 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n75 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set272 set867) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n76 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set231 set859) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n74 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set231 set872) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:39444906847∈X
  · exact FermatNineWindowBoxes.n75 c (admitChoice h (req 39444906847 hp) (kill39444906847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n76 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n64 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set231 set873) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact FermatNineWindowBoxes.n65 c (admitChoice h (req 34360786951 hp) (kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n74 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n80 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set290 set534) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n81 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set273 set933) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n79 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set273 set934) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:59860992511∈X
  · exact FermatNineWindowBoxes.n80 c (admitChoice h (req 59860992511 hp) (kill59860992511 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n81 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n82 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set245 set959) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n78 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set245 set961) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:39444906847∈X
  · exact FermatNineWindowBoxes.n79 c (admitChoice h (req 39444906847 hp) (kill39444906847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n82 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n83 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set184 set960) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n77 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set184 set961) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact FermatNineWindowBoxes.n78 c (admitChoice h (req 34360786951 hp) (kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n83 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n63 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set184 set964) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:34360131583∈X
  · exact FermatNineWindowBoxes.n64 c (admitChoice h (req 34360131583 hp) (kill34360131583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n77 c (exclude h req hp (by decide +kernel))
end FermatNineWindowBoxes
