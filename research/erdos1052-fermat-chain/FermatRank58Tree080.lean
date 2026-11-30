import BinaryNineWindowSets00
import BinaryNineWindowSets02
import BinaryNineWindowSets05
import BinaryRank56Clash02
import BinaryRank56Clash03
import BinaryRank56Clash04
import BinaryRank56Sets01
import BinaryRank56Sets14
import BinaryRank56Sets15
import FermatRank58Context
import FermatRank58Tree079

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank58Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1290 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set53 FermatRank56Midwindow.set610) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:2079620083∈X
  · exact n1291 c (admitChoice h (req 2079620083 hp) (FermatRank56Midwindow.kill2079620083 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1298 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1172 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set53 FermatRank56Midwindow.set611) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1073758207∈X
  · exact n1173 c (admitChoice h (req 1073758207 hp) (FermatRank56Midwindow.kill1073758207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1290 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1304 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra2 FermatNineWindowBoxes.extra115) : False:=by
  exact c.finish FermatNineWindowBoxes.extra2 FermatNineWindowBoxes.extra115 h 4295032831 33 122511277590791153308741380687816886819859931947648223572815494333476110336 61255638823941722073995071646618335694575192093135253347939011679528168147 [70812925930,137227434237,85533168733409]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1305 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra1 FermatNineWindowBoxes.extra225) : False:=by
  exact c.finish FermatNineWindowBoxes.extra1 FermatNineWindowBoxes.extra225 h 4295032831 34 3828477424712223540898168146494277713120622873364006986650484197921128448 1914238713759821029149971516065933741380739345268404015091271671063441317 [46365809632,65937771954,119561458183,890352064133]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1303 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra1 FermatRank56Midwindow.set563) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:3741361951∈X
  · exact n1304 c (admitChoice h (req 3741361951 hp) (FermatRank56Midwindow.kill3741361951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1305 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1306 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra0 FermatNineWindowBoxes.extra226) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1302 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatNineWindowBoxes.extra0 FermatRank56Midwindow.set563) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:3161065447∈X
  · exact n1303 c (admitChoice h (req 3161065447 hp) (FermatRank56Midwindow.kill3161065447 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1306 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1307 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set70 FermatNineWindowBoxes.extra227) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1301 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set70 FermatRank56Midwindow.set563) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:2147483647∈X
  · exact n1302 c (admitChoice h (req 2147483647 hp) (FermatRank56Midwindow.kill2147483647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1307 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1308 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set56 FermatRank56Midwindow.set573) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1300 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set56 FermatRank56Midwindow.set575) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:2079620083∈X
  · exact n1301 c (admitChoice h (req 2079620083 hp) (FermatRank56Midwindow.kill2079620083 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1308 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1309 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set46 FermatRank56Midwindow.set574) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1299 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set46 FermatRank56Midwindow.set575) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1073758207∈X
  · exact n1300 c (admitChoice h (req 1073758207 hp) (FermatRank56Midwindow.kill1073758207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1309 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1171 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set46 FermatRank56Midwindow.set613) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1073733343∈X
  · exact n1172 c (admitChoice h (req 1073733343 hp) (FermatRank56Midwindow.kill1073733343 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1299 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1310 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set40 FermatRank56Midwindow.set614) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1170 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set40 FermatRank56Midwindow.set615) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:395133181∈X
  · exact n1171 c (admitChoice h (req 395133181 hp) (FermatRank56Midwindow.kill395133181 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1310 c (exclude h req hp (by decide +kernel))

end FermatRank58Midwindow
#print axioms FermatRank58Midwindow.n1170
