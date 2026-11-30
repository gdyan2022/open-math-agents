import BinaryChildSieveSets00
import BinaryChildSieveSets01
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
import FermatRank58Context
import FermatRank58Tree064

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank58Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1064 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s32 FermatWindowSuccessorSieve.s745) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact n1065 c (admitChoice h (req 17180131327 hp) (FermatRank56Midwindow.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1066 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1062 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s32 FermatWindowSuccessorSieve.s747) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:12644257663∈X
  · exact n1063 c (admitChoice h (req 12644257663 hp) (FermatRank56Midwindow.kill12644257663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1064 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1067 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set114 FermatWindowSuccessorSieve.s756) : False:=by
  exact c.finish FermatRank56Midwindow.set114 FermatWindowSuccessorSieve.s756 h 12644257663 34 55709978791527410371665811120306929824833292330411452018982912 27854989402949008951383131905713446728992514882416317889031003 [131806485933,184494998064,320707629882,1498158521150]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1061 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set114 FermatWindowSuccessorSieve.s760) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:5091590143∈X
  · exact n1062 c (admitChoice h (req 5091590143 hp) (FermatRank56Midwindow.kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1067 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1049 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set114 FermatRank56Midwindow.set428) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4295032831∈X
  · exact n1050 c (admitChoice h (req 4295032831 hp) (FermatRank56Midwindow.kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1061 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1071 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s56 FermatWindowSuccessorSieve.s1146) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s56 FermatWindowSuccessorSieve.s1146 h 59103066626 32 31362408510866575979215844972118535767953113020598973692683785900781310312448 15681204255698607627838169418426254919390406084501388941911763264752814736683 [1891298132054,381994540026377133539972]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1072 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s37 FermatWindowSuccessorSieve.s1155) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1070 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s37 FermatWindowSuccessorSieve.s1156) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:12644257663∈X
  · exact n1071 c (admitChoice h (req 12644257663 hp) (FermatRank56Midwindow.kill12644257663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1072 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1073 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s15 FermatWindowSuccessorSieve.s1159) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s15 FermatWindowSuccessorSieve.s1159 h 12644257663 34 7477380874363559717945061915425905172336843733930343077822634196467712 3738690438275007253578527762748703248636739461164252848843700792866723 [116275420400,154695795877,238388596797,562130626087]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1069 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s15 FermatRank56Midwindow.set592) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:5091590143∈X
  · exact n1070 c (admitChoice h (req 5091590143 hp) (FermatRank56Midwindow.kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1073 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1074 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set102 FermatWindowSuccessorSieve.s1160) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1068 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set102 FermatRank56Midwindow.set592) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4295032831∈X
  · exact n1069 c (admitChoice h (req 4295032831 hp) (FermatRank56Midwindow.kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1074 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1048 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set102 FermatRank56Midwindow.set597) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:3741361951∈X
  · exact n1049 c (admitChoice h (req 3741361951 hp) (FermatRank56Midwindow.kill3741361951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1068 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1079 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s58 FermatWindowSuccessorSieve.s681) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s58 FermatWindowSuccessorSieve.s681 h 17180131327 32 125449634043466303916863379888474143071812452082395894770735143603125241249792 62724817025872129517540291265499504212725663306198150306876833318616683868719 [484949269756,3984826419854]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1080 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s41 FermatWindowSuccessorSieve.s746) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s41 FermatWindowSuccessorSieve.s746 h 17180131327 33 980075265964580499350495155378704242748534781893717927896368309399415947264 490037633053381757434156908257275233842669213978799429965218428206596621519 [227470796450,368380115757,1081646054531]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1078 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s41 FermatWindowSuccessorSieve.s748) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:12644257663∈X
  · exact n1079 c (admitChoice h (req 12644257663 hp) (FermatRank56Midwindow.kill12644257663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1080 c (exclude h req hp (by decide +kernel))

end FermatRank58Midwindow
#print axioms FermatRank58Midwindow.n1078
