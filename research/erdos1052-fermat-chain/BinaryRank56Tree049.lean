import BinaryRank56Clash04
import BinaryRank56Clash05
import BinaryRank56Context
import BinaryRank56Sets02
import BinaryRank56Sets03
import BinaryRank56Sets04
import BinaryRank56Sets10
import BinaryRank56Sets12
import BinaryRank56Tree048

/-! Finite-window proof at the remaining period 8039. -/
namespace FermatRank56Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n614 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set187 set484) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n615 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set105 set483) : False := by
  exact c.close set105 set483 h 34360131583 32 119638093989816955487120990646814482757389499742885489245162147143483392 59819046997557344472133235335041115549730906350234461370857979547702143 [722652250969,2042452879671] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n613 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set105 set484) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 17180131327∈X
  · exact n614 c (admitChoice h (req 17180131327 hp) (kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n615 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n611 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set105 set485) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 16636960663∈X
  · exact n612 c (admitChoice h (req 16636960663 hp) (kill16636960663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n613 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n609 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set105 set486) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 12644257663∈X
  · exact n610 c (admitChoice h (req 12644257663 hp) (kill12644257663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n611 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n607 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set105 set487) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 5091590143∈X
  · exact n608 c (admitChoice h (req 5091590143 hp) (kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n609 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n605 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set105 set489) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 4295032831∈X
  · exact n606 c (admitChoice h (req 4295032831 hp) (kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n607 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n618 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set157 set417) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n619 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set124 set491) : False := by
  exact c.close set124 set491 h 12644257663 32 64231192705520712185933400998054139957010724000968591840544289893109522935840768 32115596356864834288954453347123887122163116490928097563883829202693018088875259 [250384831968,636341444020] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n617 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set124 set494) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 5091590143∈X
  · exact n618 c (admitChoice h (req 5091590143 hp) (kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n619 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n621 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set141 set416) : False := by
  exact c.close set141 set416 h 12644257663 32 490037632982290249675247577689352121374267390946858963948184154699707973632 245018816531384090425367287849683099657150675395610651202364151562069341469 [194850986214,364102848558] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n622 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set89 set490) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
end FermatRank56Midwindow
