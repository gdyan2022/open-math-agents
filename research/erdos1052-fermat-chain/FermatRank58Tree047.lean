import BinaryChildSieveSets02
import BinaryChildSieveSets03
import BinaryChildSieveSets26
import BinaryChildSieveSets29
import BinaryChildSieveSets30
import BinaryRank56Clash04
import BinaryRank56Clash05
import BinaryRank56Sets02
import BinaryRank56Sets04
import BinaryRank56Sets15
import FermatRank58Context
import FermatRank58Tree046

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank58Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n774 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s95 FermatWindowSuccessorSieve.s1055) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact n775 c (admitChoice h (req 34360786951 hp) (FermatRank56Midwindow.kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n776 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n772 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s95 FermatRank56Midwindow.set626) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360131583∈X
  · exact n773 c (admitChoice h (req 34360131583 hp) (FermatRank56Midwindow.kill34360131583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n774 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n781 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s153 FermatWindowSuccessorSieve.s1193) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s153 FermatWindowSuccessorSieve.s1193 h 174839593448 32 70625098503272117300613369694557519027981949637649754428044412823592421452825030215809892352 35312549251838029774554857992735866166395090957956493417252632383036187568250268676045361231 [5594866990344,1275721980176529440627751]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n782 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s115 FermatWindowSuccessorSieve.s1192) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n780 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s115 FermatWindowSuccessorSieve.s1193) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact n781 c (admitChoice h (req 34360786951 hp) (FermatRank56Midwindow.kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n782 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n783 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set173 FermatWindowSuccessorSieve.s1054) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n779 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set173 FermatWindowSuccessorSieve.s1204) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360131583∈X
  · exact n780 c (admitChoice h (req 34360131583 hp) (FermatRank56Midwindow.kill34360131583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n783 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n771 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set173 FermatRank56Midwindow.set626) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact n772 c (admitChoice h (req 17180131327 hp) (FermatRank56Midwindow.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n779 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n787 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s154 FermatWindowSuccessorSieve.s1202) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s154 FermatWindowSuccessorSieve.s1202 h 39444906847 32 9479284901087118851134051143008698623051475012408631205787129207234102322695770122759235410069553152 4739642450669634103330446980097197596575488229782647259375983906811115396341895252528005680941297937 [1203005719404,24835279849445]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n788 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s116 FermatWindowSuccessorSieve.s1200) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s116 FermatWindowSuccessorSieve.s1200 h 39444906847 33 275875081508730366494606445852064099228884128160250501755945033841031171581293128084094976 137937540762048715609186542931840827750414703526812925797939880448901520746252691159093287 [592427887429,1054325206504,6200804706343]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n786 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s116 FermatWindowSuccessorSieve.s1202) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact n787 c (admitChoice h (req 34360786951 hp) (FermatRank56Midwindow.kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n788 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n789 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s80 FermatWindowSuccessorSieve.s1059) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n785 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s80 FermatRank56Midwindow.set634) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360131583∈X
  · exact n786 c (admitChoice h (req 34360131583 hp) (FermatRank56Midwindow.kill34360131583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n789 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n790 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set118 FermatWindowSuccessorSieve.s1205) : False:=by
  exact c.finish FermatRank56Midwindow.set118 FermatWindowSuccessorSieve.s1205 h 34360131583 35 122511277590791153308741380687816886819859931947648223572815494333476110336 61255638804155944776593232041901138093974465602370003389114454326679744629 [244732564686,298481899559,389122229851,574477817132,1165445839727]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n784 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set118 FermatRank56Midwindow.set634) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact n785 c (admitChoice h (req 17180131327 hp) (FermatRank56Midwindow.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n790 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n770 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set118 FermatRank56Midwindow.set636) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:12644257663∈X
  · exact n771 c (admitChoice h (req 12644257663 hp) (FermatRank56Midwindow.kill12644257663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n784 c (exclude h req hp (by decide +kernel))

end FermatRank58Midwindow
#print axioms FermatRank58Midwindow.n770
