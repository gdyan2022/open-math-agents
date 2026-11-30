import BinaryChildSieveSets00
import BinaryChildSieveSets01
import BinaryChildSieveSets02
import BinaryChildSieveSets03
import BinaryChildSieveSets16
import BinaryChildSieveSets17
import BinaryChildSieveSets18
import BinaryChildSieveSets19
import BinaryChildSieveSets28
import BinaryChildSieveSets29
import BinaryRank56Clash04
import BinaryRank56Clash05
import BinaryRank56Sets02
import BinaryRank56Sets10
import BinaryRank56Sets14
import FermatRank60Context
import FermatRank60Tree085

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank60Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2777 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s90 FermatWindowSuccessorSieve.s745) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact n2778 c (admitChoice h (req 34360786951 hp) (FermatRank56Midwindow.kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2779 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2780 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s32 FermatWindowSuccessorSieve.s744) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2776 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s32 FermatWindowSuccessorSieve.s745) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact n2777 c (admitChoice h (req 17180131327 hp) (FermatRank56Midwindow.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2780 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2774 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s32 FermatWindowSuccessorSieve.s747) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:12644257663∈X
  · exact n2775 c (admitChoice h (req 12644257663 hp) (FermatRank56Midwindow.kill12644257663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2776 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2781 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set114 FermatWindowSuccessorSieve.s756) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2773 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set114 FermatWindowSuccessorSieve.s760) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:5091590143∈X
  · exact n2774 c (admitChoice h (req 5091590143 hp) (FermatRank56Midwindow.kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2781 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2761 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set114 FermatRank56Midwindow.set428) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4295032831∈X
  · exact n2762 c (admitChoice h (req 4295032831 hp) (FermatRank56Midwindow.kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2773 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2786 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s101 FermatWindowSuccessorSieve.s1146) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2788 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s131 FermatWindowSuccessorSieve.s1145) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2789 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s56 FermatWindowSuccessorSieve.s1144) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s56 FermatWindowSuccessorSieve.s1144 h 239447164927 34 31362408510866575979215844972118535767953113020598973692683785900781310312448 15681204255698607627838169418426254919390406084501388941911763264752814736683 [2009504265308,2589594236204,3735253399732,7060319945516]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2787 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s56 FermatWindowSuccessorSieve.s1145) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact n2788 c (admitChoice h (req 34360786951 hp) (FermatRank56Midwindow.kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2789 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2785 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s56 FermatWindowSuccessorSieve.s1146) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact n2786 c (admitChoice h (req 17180131327 hp) (FermatRank56Midwindow.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2787 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2790 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s37 FermatWindowSuccessorSieve.s1155) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2784 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s37 FermatWindowSuccessorSieve.s1156) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:12644257663∈X
  · exact n2785 c (admitChoice h (req 12644257663 hp) (FermatRank56Midwindow.kill12644257663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2790 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2791 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s15 FermatWindowSuccessorSieve.s1159) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2783 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s15 FermatRank56Midwindow.set592) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:5091590143∈X
  · exact n2784 c (admitChoice h (req 5091590143 hp) (FermatRank56Midwindow.kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2791 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2792 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set102 FermatWindowSuccessorSieve.s1160) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2782 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set102 FermatRank56Midwindow.set592) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4295032831∈X
  · exact n2783 c (admitChoice h (req 4295032831 hp) (FermatRank56Midwindow.kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2792 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2760 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set102 FermatRank56Midwindow.set597) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:3741361951∈X
  · exact n2761 c (admitChoice h (req 3741361951 hp) (FermatRank56Midwindow.kill3741361951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2782 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2799 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s146 FermatWindowSuccessorSieve.s681) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2800 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s103 FermatWindowSuccessorSieve.s678) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s103 FermatWindowSuccessorSieve.s678 h 4398113619967 33 2155241187916290761634473660317939771505999261761268549049298218206630755903109412683776 1077620593966528741820495353955112506628016640223669235356629347627723862837834847260113 [4241911995328]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2798 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s103 FermatWindowSuccessorSieve.s681) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact n2799 c (admitChoice h (req 34360786951 hp) (FermatRank56Midwindow.kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2800 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2801 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s58 FermatWindowSuccessorSieve.s679) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2797 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s58 FermatWindowSuccessorSieve.s681) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact n2798 c (admitChoice h (req 17180131327 hp) (FermatRank56Midwindow.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2801 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2802 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s41 FermatWindowSuccessorSieve.s746) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2796 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s41 FermatWindowSuccessorSieve.s748) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:12644257663∈X
  · exact n2797 c (admitChoice h (req 12644257663 hp) (FermatRank56Midwindow.kill12644257663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2802 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2803 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s19 FermatWindowSuccessorSieve.s757) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2795 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s19 FermatWindowSuccessorSieve.s761) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:5091590143∈X
  · exact n2796 c (admitChoice h (req 5091590143 hp) (FermatRank56Midwindow.kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2803 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2804 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s6 FermatWindowSuccessorSieve.s759) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2794 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s6 FermatWindowSuccessorSieve.s761) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4295032831∈X
  · exact n2795 c (admitChoice h (req 4295032831 hp) (FermatRank56Midwindow.kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2804 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2805 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set81 FermatWindowSuccessorSieve.s1161) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2793 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set81 FermatRank56Midwindow.set594) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:3741361951∈X
  · exact n2794 c (admitChoice h (req 3741361951 hp) (FermatRank56Midwindow.kill3741361951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2805 c (exclude h req hp (by decide +kernel))

end FermatRank60Midwindow
#print axioms FermatRank60Midwindow.n2793
