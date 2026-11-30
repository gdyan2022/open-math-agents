import BinaryNineWindowBoxes
import BinaryNineWindowTree001
import BinaryNineWindowTree002
import BinaryNineWindowTree003
import BinaryRank56Clash04
import BinaryRank56Clash05
import BinaryRank56Sets02
import BinaryRank56Sets04
import BinaryRank56Sets05
import BinaryRank56Sets06
import BinaryRank56Sets07
import BinaryRank56Sets10
import BinaryRank56Sets13
import BinaryRank56Sets20
import BinaryRank56Sets22
import BinaryRank56Sets23
import BinaryRank56Sets24

/-! Nine covering intervals for the small ordinary-prime selection. -/
namespace FermatNineWindowBoxes
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest FermatRank56Midwindow
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n59 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set184 set966) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:33273350167∈X
  · exact FermatNineWindowBoxes.n60 c (admitChoice h (req 33273350167 hp) (kill33273350167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n63 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n85 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set216 set936) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n86 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set94 set963) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n84 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set94 set965) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:33273350167∈X
  · exact FermatNineWindowBoxes.n85 c (admitChoice h (req 33273350167 hp) (kill33273350167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n86 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n58 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set94 set966) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact FermatNineWindowBoxes.n59 c (admitChoice h (req 17180131327 hp) (kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n84 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n48 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set94 set985) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:7482723967∈X
  · exact FermatNineWindowBoxes.n49 c (admitChoice h (req 7482723967 hp) (kill7482723967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n58 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n46 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set94 set986) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:5091590143∈X
  · exact FermatNineWindowBoxes.n47 c (admitChoice h (req 5091590143 hp) (kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n48 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n44 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set94 set987) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:4295032831∈X
  · exact FermatNineWindowBoxes.n45 c (admitChoice h (req 4295032831 hp) (kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n46 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n90 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set165 set528) : covered (X∩oldPool):=by
  exact False.elim (upper_fail h c.high (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n92 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set191 set922) : covered (X∩oldPool):=by
  exact False.elim (upper_fail h c.high (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n95 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set238 set815) : covered (X∩oldPool):=by
  exact False.elim (upper_fail h c.high (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n97 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set256 set888) : covered (X∩oldPool):=by
  exact False.elim (upper_fail h c.high (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n99 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set294 set437) : covered (X∩oldPool):=by
  exact False.elim (upper_fail h c.high (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n101 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set303 set436) : covered (X∩oldPool):=by
  exact False.elim (upper_fail h c.high (by decide +kernel))
end FermatNineWindowBoxes
