import BinaryNineWindowBoxes
import BinaryNineWindowTree008
import BinaryNineWindowTree009
import BinaryNineWindowTree013
import BinaryRank56Clash03
import BinaryRank56Clash04
import BinaryRank56Sets01
import BinaryRank56Sets02
import BinaryRank56Sets03
import BinaryRank56Sets04
import BinaryRank56Sets11
import BinaryRank56Sets16
import BinaryRank56Sets17
import BinaryRank56Sets22
import BinaryRank56Sets24
import BinaryRank56Sets25

/-! Nine covering intervals for the small ordinary-prime selection. -/
namespace FermatNineWindowBoxes
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest FermatRank56Midwindow
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n150 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set57 set1011) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:4295032831∈X
  · exact FermatNineWindowBoxes.n151 c (admitChoice h (req 4295032831 hp) (kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n152 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n148 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set57 set1012) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:2147483647∈X
  · exact FermatNineWindowBoxes.n149 c (admitChoice h (req 2147483647 hp) (kill2147483647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n150 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n146 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set57 set1013) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:2079620083∈X
  · exact FermatNineWindowBoxes.n147 c (admitChoice h (req 2079620083 hp) (kill2079620083 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n148 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n144 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set57 set1014) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:1108813087∈X
  · exact FermatNineWindowBoxes.n145 c (admitChoice h (req 1108813087 hp) (kill1108813087 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n146 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n221 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set76 set469) : covered (X∩oldPool):=by
  exact False.elim (upper_fail h c.high (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n223 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set87 set666) : covered (X∩oldPool):=by
  exact False.elim (upper_fail h c.high (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n225 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set120 set665) : covered (X∩oldPool):=by
  exact False.elim (upper_fail h c.high (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n226 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set63 set664) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n224 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set63 set665) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:4295032831∈X
  · exact FermatNineWindowBoxes.n225 c (admitChoice h (req 4295032831 hp) (kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n226 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n222 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set63 set666) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:2147483647∈X
  · exact FermatNineWindowBoxes.n223 c (admitChoice h (req 2147483647 hp) (kill2147483647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n224 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n220 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set63 set667) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:2079620083∈X
  · exact FermatNineWindowBoxes.n221 c (admitChoice h (req 2079620083 hp) (kill2079620083 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n222 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n230 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set123 set979) : covered (X∩oldPool):=by
  exact False.elim (upper_fail h c.high (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n232 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set140 set904) : covered (X∩oldPool):=by
  exact False.elim (upper_fail h c.high (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n235 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set180 set688) : covered (X∩oldPool):=by
  exact False.elim (upper_fail h c.high (by decide +kernel))
end FermatNineWindowBoxes
