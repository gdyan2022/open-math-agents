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
import FermatRank58Context
import FermatRank58Tree007

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank58Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n157 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set260 FermatRank56Midwindow.set860) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:59860992511∈X
  · exact n158 c (admitChoice h (req 59860992511 hp) (FermatRank56Midwindow.kill59860992511 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n159 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n151 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set260 FermatRank56Midwindow.set873) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:39444906847∈X
  · exact n152 c (admitChoice h (req 39444906847 hp) (FermatRank56Midwindow.kill39444906847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n157 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n161 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set272 FermatRank56Midwindow.set867) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n162 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set231 FermatRank56Midwindow.set859) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n160 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set231 FermatRank56Midwindow.set872) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:39444906847∈X
  · exact n161 c (admitChoice h (req 39444906847 hp) (FermatRank56Midwindow.kill39444906847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n162 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n150 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set231 FermatRank56Midwindow.set873) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact n151 c (admitChoice h (req 34360786951 hp) (FermatRank56Midwindow.kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n160 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n166 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set290 FermatRank56Midwindow.set534) : False:=by
  exact c.finish FermatRank56Midwindow.set290 FermatRank56Midwindow.set534 h 404616347647 35 5909302959223160576362943292885129337936466393937052869811147386678575915597824 2954651479670089353027754022563957157799319102275770137579024693837256630533957 [1767466324408,1961816079812,2220815934096,2583160312845,3126118893225]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n167 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set273 FermatRank56Midwindow.set933) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n165 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set273 FermatRank56Midwindow.set934) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:59860992511∈X
  · exact n166 c (admitChoice h (req 59860992511 hp) (FermatRank56Midwindow.kill59860992511 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n167 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n168 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set245 FermatRank56Midwindow.set959) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n164 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set245 FermatRank56Midwindow.set961) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:39444906847∈X
  · exact n165 c (admitChoice h (req 39444906847 hp) (FermatRank56Midwindow.kill39444906847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n168 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n169 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set184 FermatRank56Midwindow.set960) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n163 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set184 FermatRank56Midwindow.set961) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact n164 c (admitChoice h (req 34360786951 hp) (FermatRank56Midwindow.kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n169 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n149 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set184 FermatRank56Midwindow.set964) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360131583∈X
  · exact n150 c (admitChoice h (req 34360131583 hp) (FermatRank56Midwindow.kill34360131583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n163 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n59 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set184 FermatRank56Midwindow.set966) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:33273350167∈X
  · exact n60 c (admitChoice h (req 33273350167 hp) (FermatRank56Midwindow.kill33273350167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n149 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n171 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set216 FermatRank56Midwindow.set936) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)

end FermatRank58Midwindow
#print axioms FermatRank58Midwindow.n171
