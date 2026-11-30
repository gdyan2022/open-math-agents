import BinaryNineWindowBoxes
import BinaryNineWindowTree009
import BinaryRank56Clash04
import BinaryRank56Clash05
import BinaryRank56Clash06
import BinaryRank56Clash07
import BinaryRank56Sets03
import BinaryRank56Sets05
import BinaryRank56Sets07
import BinaryRank56Sets16
import BinaryRank56Sets18
import BinaryRank56Sets21
import BinaryRank56Sets22
import BinaryRank56Sets23

/-! Nine covering intervals for the small ordinary-prime selection. -/
namespace FermatNineWindowBoxes
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest FermatRank56Midwindow
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n172 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set309 set855) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:532373602687∈X
  · exact FermatNineWindowBoxes.n173 c (admitChoice h (req 532373602687 hp) (kill532373602687 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n174 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n175 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set137 set913) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n171 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set137 set914) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:404616347647∈X
  · exact FermatNineWindowBoxes.n172 c (admitChoice h (req 404616347647 hp) (kill404616347647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n175 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n169 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set137 set915) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:119723583487∈X
  · exact FermatNineWindowBoxes.n170 c (admitChoice h (req 119723583487 hp) (kill119723583487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n171 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n167 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set137 set916) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:88114671487∈X
  · exact FermatNineWindowBoxes.n168 c (admitChoice h (req 88114671487 hp) (kill88114671487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n169 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n165 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set137 set917) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:59860992511∈X
  · exact FermatNineWindowBoxes.n166 c (admitChoice h (req 59860992511 hp) (kill59860992511 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n167 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n163 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set137 set918) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact FermatNineWindowBoxes.n164 c (admitChoice h (req 34360786951 hp) (kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n165 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n161 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set137 set928) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:34360131583∈X
  · exact FermatNineWindowBoxes.n162 c (admitChoice h (req 34360131583 hp) (kill34360131583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n163 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n159 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set137 set929) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:33273350167∈X
  · exact FermatNineWindowBoxes.n160 c (admitChoice h (req 33273350167 hp) (kill33273350167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n161 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n157 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set137 set930) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:25288523647∈X
  · exact FermatNineWindowBoxes.n158 c (admitChoice h (req 25288523647 hp) (kill25288523647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n159 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n155 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set137 set931) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact FermatNineWindowBoxes.n156 c (admitChoice h (req 17180131327 hp) (kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n157 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n153 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set137 set932) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:7482723967∈X
  · exact FermatNineWindowBoxes.n154 c (admitChoice h (req 7482723967 hp) (kill7482723967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n155 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n179 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set210 set754) : covered (X∩oldPool):=by
  exact False.elim (upper_fail h c.high (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n181 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set223 set677) : covered (X∩oldPool):=by
  exact False.elim (upper_fail h c.high (by decide +kernel))
end FermatNineWindowBoxes
