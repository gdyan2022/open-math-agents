import BinaryNineWindowSets01
import BinaryNineWindowSets02
import BinaryNineWindowSets06
import BinaryRank56Clash05
import BinaryRank56Sets04
import BinaryRank56Sets05
import BinaryRank56Sets11
import BinaryRank56Sets22
import FermatRank58Context
import FermatRank58Tree038

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank58Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n642 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set196 FermatRank56Midwindow.set459) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact n643 c (admitChoice h (req 34360786951 hp) (FermatRank56Midwindow.kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n652 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n640 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set196 FermatRank56Midwindow.set462) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:25288523647∈X
  · exact n641 c (admitChoice h (req 25288523647 hp) (FermatRank56Midwindow.kill25288523647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n642 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n653 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set166 FermatRank56Midwindow.set460) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n639 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set166 FermatRank56Midwindow.set462) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact n640 c (admitChoice h (req 17180131327 hp) (FermatRank56Midwindow.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n653 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n623 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set166 FermatRank56Midwindow.set463) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:16636960663∈X
  · exact n624 c (admitChoice h (req 16636960663 hp) (FermatRank56Midwindow.kill16636960663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n639 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n659 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra93 FermatNineWindowBoxes.extra252) : False:=by
  exact c.finish FermatNineWindowBoxes.extra93 FermatNineWindowBoxes.extra252 h 133320079490 32 893015867474002440699343595255819899230657843959203233104807755917026206051963594421846283194143342592 446507933740350362770269572218084613630964884294458079819920736602740911294154852643851549947681931007 [4266242543707,4341041868518953321297892]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n660 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra70 FermatNineWindowBoxes.extra251) : False:=by
  exact c.finish FermatNineWindowBoxes.extra70 FermatNineWindowBoxes.extra251 h 59860992511 33 25989389262867964151025000518906040310955269414668999432664907491348838012258212217614237696 12994694631909635822190036785402977414798758178024188751646054714445207331891729136080214857 [901548502137,1608176097761,9708893385443]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n658 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra70 FermatNineWindowBoxes.extra252) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact n659 c (admitChoice h (req 34360786951 hp) (FermatRank56Midwindow.kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n660 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n662 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra83 FermatNineWindowBoxes.extra255) : False:=by
  exact c.finish FermatNineWindowBoxes.extra83 FermatNineWindowBoxes.extra255 h 59860992511 33 6813170375625628972620724451109465783925307037042260994757139251075944565215786700606127038529536 3406585187937509958316793141724745624048693315597402677459727973073714805425307621588328894268163 [901534830359,1608131236402,9707205785171]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n663 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set215 FermatNineWindowBoxes.extra254) : False:=by
  exact c.finish FermatRank56Midwindow.set215 FermatNineWindowBoxes.extra254 h 59860992511 34 198283304312652314384651188040970156180994181935646052800482997828283981416764924755968 99141652162840476101317949169479882208553824562183051308070955626516692738284066827813 [517447214456,673444432236,990821087732,1988316814251]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n661 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set215 FermatNineWindowBoxes.extra255) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact n662 c (admitChoice h (req 34360786951 hp) (FermatRank56Midwindow.kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n663 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n657 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set215 FermatRank56Midwindow.set902) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360131583∈X
  · exact n658 c (admitChoice h (req 34360131583 hp) (FermatRank56Midwindow.kill34360131583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n661 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n664 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set201 FermatRank56Midwindow.set899) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n656 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set201 FermatRank56Midwindow.set902) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:25288523647∈X
  · exact n657 c (admitChoice h (req 25288523647 hp) (FermatRank56Midwindow.kill25288523647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n664 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n665 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set179 FermatRank56Midwindow.set900) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n655 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set179 FermatRank56Midwindow.set902) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact n656 c (admitChoice h (req 17180131327 hp) (FermatRank56Midwindow.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n665 c (exclude h req hp (by decide +kernel))

end FermatRank58Midwindow
#print axioms FermatRank58Midwindow.n655
