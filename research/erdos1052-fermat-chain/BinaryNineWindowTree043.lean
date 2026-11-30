import BinaryNineWindowBoxes
import BinaryNineWindowSets00
import BinaryNineWindowSets02
import BinaryNineWindowSets05
import BinaryNineWindowTree042
import BinaryRank56Clash03
import BinaryRank56Clash04
import BinaryRank56Clash05
import BinaryRank56Sets01
import BinaryRank56Sets14

/-! Nine covering intervals for the small ordinary-prime selection. -/
namespace FermatNineWindowBoxes
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest FermatRank56Midwindow
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n622 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra16 extra112) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:16636960663∈X
  · exact FermatNineWindowBoxes.n623 c (admitChoice h (req 16636960663 hp) (kill16636960663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n624 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n627 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra8 extra113) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n621 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra8 extra115) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:5091590143∈X
  · exact FermatNineWindowBoxes.n622 c (admitChoice h (req 5091590143 hp) (kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n627 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n628 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra2 extra114) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n620 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra2 extra115) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:4295032831∈X
  · exact FermatNineWindowBoxes.n621 c (admitChoice h (req 4295032831 hp) (kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n628 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n629 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra1 extra225) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n619 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra1 set563) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:3741361951∈X
  · exact FermatNineWindowBoxes.n620 c (admitChoice h (req 3741361951 hp) (kill3741361951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n629 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n630 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra0 extra226) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n618 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra0 set563) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:3161065447∈X
  · exact FermatNineWindowBoxes.n619 c (admitChoice h (req 3161065447 hp) (kill3161065447 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n630 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n631 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set70 extra227) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n617 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set70 set563) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:2147483647∈X
  · exact FermatNineWindowBoxes.n618 c (admitChoice h (req 2147483647 hp) (kill2147483647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n631 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n632 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set56 set573) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n616 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set56 set575) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:2079620083∈X
  · exact FermatNineWindowBoxes.n617 c (admitChoice h (req 2079620083 hp) (kill2079620083 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n632 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n633 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set46 set574) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
end FermatNineWindowBoxes
