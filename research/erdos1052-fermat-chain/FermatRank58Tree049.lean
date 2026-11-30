import BinaryNineWindowSets00
import BinaryNineWindowSets01
import BinaryNineWindowSets02
import BinaryNineWindowSets03
import BinaryNineWindowSets04
import BinaryRank56Clash04
import BinaryRank56Clash05
import BinaryRank56Sets02
import BinaryRank56Sets03
import BinaryRank56Sets04
import BinaryRank56Sets10
import BinaryRank56Sets12
import FermatRank58Context
import FermatRank58Tree048

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank58Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n808 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set170 FermatRank56Midwindow.set482) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n810 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set177 FermatRank56Midwindow.set485) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n812 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set187 FermatRank56Midwindow.set484) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n815 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra84 FermatNineWindowBoxes.extra143) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n816 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra51 FermatNineWindowBoxes.extra141) : False:=by
  exact c.finish FermatNineWindowBoxes.extra51 FermatNineWindowBoxes.extra141 h 4398113619967 33 15681204255433287989607922486059267883976556510299486846341892950390655156224 7840602127835647311052789628794217828179843074442608061903476823555365725227 [2174224033198]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n814 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra51 FermatNineWindowBoxes.extra143) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact n815 c (admitChoice h (req 34360786951 hp) (FermatRank56Midwindow.kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n816 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n817 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set105 FermatNineWindowBoxes.extra187) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n813 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set105 FermatRank56Midwindow.set483) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360131583∈X
  · exact n814 c (admitChoice h (req 34360131583 hp) (FermatRank56Midwindow.kill34360131583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n817 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n811 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set105 FermatRank56Midwindow.set484) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact n812 c (admitChoice h (req 17180131327 hp) (FermatRank56Midwindow.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n813 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n809 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set105 FermatRank56Midwindow.set485) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:16636960663∈X
  · exact n810 c (admitChoice h (req 16636960663 hp) (FermatRank56Midwindow.kill16636960663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n811 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n807 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set105 FermatRank56Midwindow.set486) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:12644257663∈X
  · exact n808 c (admitChoice h (req 12644257663 hp) (FermatRank56Midwindow.kill12644257663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n809 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n805 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set105 FermatRank56Midwindow.set487) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:5091590143∈X
  · exact n806 c (admitChoice h (req 5091590143 hp) (FermatRank56Midwindow.kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n807 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n803 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set105 FermatRank56Midwindow.set489) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4295032831∈X
  · exact n804 c (admitChoice h (req 4295032831 hp) (FermatRank56Midwindow.kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n805 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n820 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set157 FermatRank56Midwindow.set417) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n823 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra29 FermatNineWindowBoxes.extra195) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n825 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra40 FermatNineWindowBoxes.extra194) : False:=by
  exact upper_fail h c.high (by decide +kernel)

end FermatRank58Midwindow
#print axioms FermatRank58Midwindow.n825
