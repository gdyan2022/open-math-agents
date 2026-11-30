import BinaryNineWindowSets00
import BinaryNineWindowSets05
import BinaryNineWindowSets06
import BinaryRank56Clash03
import BinaryRank56Clash04
import BinaryRank56Clash05
import BinaryRank56Sets00
import BinaryRank56Sets01
import BinaryRank56Sets02
import BinaryRank56Sets15
import BinaryRank56Sets16
import FermatRank58Context
import FermatRank58Tree070

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank58Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1159 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra36 FermatNineWindowBoxes.extra233) : False:=by
  exact c.finish FermatNineWindowBoxes.extra36 FermatNineWindowBoxes.extra233 h 35562966433 32 68967718013321304372303157130174072688191976376360593569577542982612184188899501205880832 34483859007630308614348665882081749135790066852306916141335569867136411527393397903576601 [1138014925859,44462074675703596756365]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1160 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra10 FermatNineWindowBoxes.extra232) : False:=by
  exact c.finish FermatNineWindowBoxes.extra10 FermatNineWindowBoxes.extra232 h 34360131583 33 4014388289390921725339628156431172578297998466636668632663524595300007719993344 2007194144868733727482796085501759513749616103403545079392952760700186673689063 [382272243563,559221422302,1102460664813]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1158 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra10 FermatNineWindowBoxes.extra233) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact n1159 c (admitChoice h (req 17180131327 hp) (FermatRank56Midwindow.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1160 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1161 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set103 FermatNineWindowBoxes.extra246) : False:=by
  exact c.finish FermatRank56Midwindow.set103 FermatNineWindowBoxes.extra246 h 17180131327 34 122509408245572562418811894422338030343566847736714740987046038674926993408 61254704140104713997491000357905260899739431166377180464133673851343439903 [120256836530,146979284312,192406365989,286750576713]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1157 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set103 FermatNineWindowBoxes.extra248) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:5091590143∈X
  · exact n1158 c (admitChoice h (req 5091590143 hp) (FermatRank56Midwindow.kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1161 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1147 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set103 FermatRank56Midwindow.set651) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4295032831∈X
  · exact n1148 c (admitChoice h (req 4295032831 hp) (FermatRank56Midwindow.kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1157 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1162 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set85 FermatRank56Midwindow.set652) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1146 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set85 FermatRank56Midwindow.set654) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:3161065447∈X
  · exact n1147 c (admitChoice h (req 3161065447 hp) (FermatRank56Midwindow.kill3161065447 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1162 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1163 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set60 FermatRank56Midwindow.set653) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1145 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set60 FermatRank56Midwindow.set654) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:2147483647∈X
  · exact n1146 c (admitChoice h (req 2147483647 hp) (FermatRank56Midwindow.kill2147483647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1163 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1103 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set60 FermatRank56Midwindow.set656) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:2079620083∈X
  · exact n1104 c (admitChoice h (req 2079620083 hp) (FermatRank56Midwindow.kill2079620083 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1145 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1164 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set52 FermatRank56Midwindow.set655) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1102 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set52 FermatRank56Midwindow.set656) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1073758207∈X
  · exact n1103 c (admitChoice h (req 1073758207 hp) (FermatRank56Midwindow.kill1073758207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1164 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1165 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set44 FermatRank56Midwindow.set627) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1101 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set44 FermatRank56Midwindow.set659) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1073733343∈X
  · exact n1102 c (admitChoice h (req 1073733343 hp) (FermatRank56Midwindow.kill1073733343 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1165 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1166 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set37 FermatRank56Midwindow.set658) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)

end FermatRank58Midwindow
#print axioms FermatRank58Midwindow.n1166
