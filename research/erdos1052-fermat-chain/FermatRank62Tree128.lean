import BinaryNineWindowSets01
import BinaryNineWindowSets02
import BinaryNineWindowSets04
import BinaryNineWindowSets05
import BinaryNineWindowSets06
import BinaryRank56Clash04
import BinaryRank56Clash05
import BinaryRank56Clash06
import BinaryRank56Clash07
import BinaryRank56Clash08
import BinaryRank56Sets01
import BinaryRank56Sets03
import BinaryRank56Sets04
import BinaryRank56Sets05
import BinaryRank56Sets06
import BinaryRank56Sets07
import BinaryRank56Sets11
import BinaryRank56Sets22
import BinaryRank56Sets24
import FermatOrdinaryCountContext
import FermatRank62Tree127

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank62Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4120 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set313 FermatRank56Midwindow.set452) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4398113619967∈X
  · exact n4121 c (admitChoice h (req 4398113619967 hp) (FermatRank56Midwindow.kill4398113619967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4122 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4127 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set250 FermatRank56Midwindow.set457) : False:=by
  exact c.finish FermatRank56Midwindow.set250 FermatRank56Midwindow.set457 h 3236980172827 38 851646296953203621577590556388683222990663379630282624344642406384493070651973337575765879816192 425823148477714841290866688819998073967269544122315582226903603047576663548320059497262759006693 [14538037917234,16052737226242,18036316560820,20746358676697,24671414358218,30864682052149,42091234403162,68686889690848,210683804696972]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4119 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set250 FermatRank56Midwindow.set459) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:404616347647∈X
  · exact n4120 c (admitChoice h (req 404616347647 hp) (FermatRank56Midwindow.kill404616347647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4127 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4128 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set196 FermatRank56Midwindow.set455) : False:=by
  exact c.finish FermatRank56Midwindow.set196 FermatRank56Midwindow.set455 h 404616347647 39 24785413039081539298081398505121269522624272741955756600060374728535497677095615594496 12392706519933826334292755844048132841824258954595663684946771551244401636065429457843 [1229633211727,1299354170135,1381946936810,1481338587030,1603234536116,1756253680186,1954060276152,2219688690637,2595237033356,3166734255975]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4118 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set196 FermatRank56Midwindow.set459) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact n4119 c (admitChoice h (req 34360786951 hp) (FermatRank56Midwindow.kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4128 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4116 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set196 FermatRank56Midwindow.set462) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:25288523647∈X
  · exact n4117 c (admitChoice h (req 25288523647 hp) (FermatRank56Midwindow.kill25288523647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4118 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4129 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set166 FermatRank56Midwindow.set460) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4115 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set166 FermatRank56Midwindow.set462) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact n4116 c (admitChoice h (req 17180131327 hp) (FermatRank56Midwindow.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4129 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4005 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set166 FermatRank56Midwindow.set463) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:16636960663∈X
  · exact n4006 c (admitChoice h (req 16636960663 hp) (FermatRank56Midwindow.kill16636960663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4115 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4136 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatNineWindowBoxes.extra97 FermatNineWindowBoxes.extra223) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4138 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatNineWindowBoxes.extra98 FermatNineWindowBoxes.extra171) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4139 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatNineWindowBoxes.extra93 FermatNineWindowBoxes.extra249) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4137 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatNineWindowBoxes.extra93 FermatNineWindowBoxes.extra250) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:88114671487∈X
  · exact n4138 c (admitChoice h (req 88114671487 hp) (FermatRank56Midwindow.kill88114671487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4139 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4135 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatNineWindowBoxes.extra93 FermatNineWindowBoxes.extra252) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:59860992511∈X
  · exact n4136 c (admitChoice h (req 59860992511 hp) (FermatRank56Midwindow.kill59860992511 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4137 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4140 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatNineWindowBoxes.extra70 FermatNineWindowBoxes.extra251) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4134 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatNineWindowBoxes.extra70 FermatNineWindowBoxes.extra252) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact n4135 c (admitChoice h (req 34360786951 hp) (FermatRank56Midwindow.kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4140 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4143 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatNineWindowBoxes.extra96 FermatNineWindowBoxes.extra221) : False:=by
  exact c.finish FermatNineWindowBoxes.extra96 FermatNineWindowBoxes.extra221 h 404616347647 36 3488343232320322033981810918968046481369757202965637629315655296550883617390482790710337043727122432 1744171616194868067295506253436782869648089076056508990300379198739981293223620962760864339388339293 [1809147640953,2008332114914,2273347358960,2643289849031,3195856430525,4110594382511,5917146425233]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4144 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatNineWindowBoxes.extra83 FermatNineWindowBoxes.extra253) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4142 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatNineWindowBoxes.extra83 FermatNineWindowBoxes.extra255) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:59860992511∈X
  · exact n4143 c (admitChoice h (req 59860992511 hp) (FermatRank56Midwindow.kill59860992511 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4144 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4145 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set215 FermatNineWindowBoxes.extra254) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4141 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set215 FermatNineWindowBoxes.extra255) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact n4142 c (admitChoice h (req 34360786951 hp) (FermatRank56Midwindow.kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4145 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4133 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set215 FermatRank56Midwindow.set902) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360131583∈X
  · exact n4134 c (admitChoice h (req 34360131583 hp) (FermatRank56Midwindow.kill34360131583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4141 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4146 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set201 FermatRank56Midwindow.set899) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4132 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set201 FermatRank56Midwindow.set902) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:25288523647∈X
  · exact n4133 c (admitChoice h (req 25288523647 hp) (FermatRank56Midwindow.kill25288523647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4146 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4147 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set179 FermatRank56Midwindow.set900) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4131 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set179 FermatRank56Midwindow.set902) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact n4132 c (admitChoice h (req 17180131327 hp) (FermatRank56Midwindow.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4147 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4148 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set155 FermatRank56Midwindow.set901) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4130 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set155 FermatRank56Midwindow.set902) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:16636960663∈X
  · exact n4131 c (admitChoice h (req 16636960663 hp) (FermatRank56Midwindow.kill16636960663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4148 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4004 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set155 FermatRank56Midwindow.set903) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:7482723967∈X
  · exact n4005 c (admitChoice h (req 7482723967 hp) (FermatRank56Midwindow.kill7482723967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4130 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4149 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set121 FermatRank56Midwindow.set974) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4003 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set121 FermatRank56Midwindow.set976) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:5091590143∈X
  · exact n4004 c (admitChoice h (req 5091590143 hp) (FermatRank56Midwindow.kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4149 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4150 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set67 FermatRank56Midwindow.set975) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)

end FermatRank62Midwindow
#print axioms FermatRank62Midwindow.n4150
