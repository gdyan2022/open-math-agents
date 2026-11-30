import BinaryRank56Clash00
import BinaryRank56Clash01
import BinaryRank56Clash02
import BinaryRank56Sets00
import BinaryRank56Sets15
import BinaryRank56Sets19
import BinaryRank56Sets25
import FermatRank58Context
import FermatRank58Tree000
import FermatRank58Tree067
import FermatRank58Tree072
import FermatRank58Tree080

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank58Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1311 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set32 FermatRank56Midwindow.set612) : False:=by
  exact c.finish FermatRank56Midwindow.set32 FermatRank56Midwindow.set612 h 1073733343 40 2003593843420098385220268792562489229312 1001796932248804084609251885509708079709 [3802335067,4067363248,4389414235,4789109823,5298378367,5969434634,6893934136,8248882345,10426128786,14500331814]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1169 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set32 FermatRank56Midwindow.set615) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:197566591∈X
  · exact n1170 c (admitChoice h (req 197566591 hp) (FermatRank56Midwindow.kill197566591 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1311 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1312 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set20 FermatRank56Midwindow.set769) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1168 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set20 FermatRank56Midwindow.set770) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:116917561∈X
  · exact n1169 c (admitChoice h (req 116917561 hp) (FermatRank56Midwindow.kill116917561 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1312 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1098 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set20 FermatRank56Midwindow.set771) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:116916223∈X
  · exact n1099 c (admitChoice h (req 116916223 hp) (FermatRank56Midwindow.kill116916223 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1168 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1313 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set19 FermatRank56Midwindow.set772) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1097 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set19 FermatRank56Midwindow.set773) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:33554167∈X
  · exact n1098 c (admitChoice h (req 33554167 hp) (FermatRank56Midwindow.kill33554167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1313 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1314 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set16 FermatRank56Midwindow.set777) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1096 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set16 FermatRank56Midwindow.set778) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:16777183∈X
  · exact n1097 c (admitChoice h (req 16777183 hp) (FermatRank56Midwindow.kill16777183 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1314 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1315 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set13 FermatRank56Midwindow.set768) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1095 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set13 FermatRank56Midwindow.set778) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:12347911∈X
  · exact n1096 c (admitChoice h (req 12347911 hp) (FermatRank56Midwindow.kill12347911 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1315 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1316 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set9 FermatRank56Midwindow.set780) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1094 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set9 FermatRank56Midwindow.set781) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4194271∈X
  · exact n1095 c (admitChoice h (req 4194271 hp) (FermatRank56Midwindow.kill4194271 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1316 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n18 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set9 FermatRank56Midwindow.set1026) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:3086977∈X
  · exact n19 c (admitChoice h (req 3086977 hp) (FermatRank56Midwindow.kill3086977 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1094 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n16 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set9 FermatRank56Midwindow.set1027) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1048573∈X
  · exact n17 c (admitChoice h (req 1048573 hp) (FermatRank56Midwindow.kill1048573 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n18 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n14 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set9 FermatRank56Midwindow.set1028) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1015423∈X
  · exact n15 c (admitChoice h (req 1015423 hp) (FermatRank56Midwindow.kill1015423 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n16 c (exclude h req hp (by decide +kernel))

end FermatRank58Midwindow
#print axioms FermatRank58Midwindow.n14
