import BinaryRank56Clash00
import BinaryRank56Clash01
import BinaryRank56Clash02
import BinaryRank56Clash03
import BinaryRank56Sets00
import BinaryRank56Sets01
import BinaryRank56Sets14
import BinaryRank56Sets15
import BinaryRank56Sets19
import BinaryRank56Sets21
import BinaryRank56Sets24
import BinaryRank56Sets25
import FermatRank60Context
import FermatRank60Tree000
import FermatRank60Tree087
import FermatRank60Tree091
import FermatRank60Tree099

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank60Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3205 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set70 FermatRank56Midwindow.set563) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:2147483647∈X
  · exact n3206 c (admitChoice h (req 2147483647 hp) (FermatRank56Midwindow.kill2147483647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3219 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3220 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set56 FermatRank56Midwindow.set573) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3204 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set56 FermatRank56Midwindow.set575) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:2079620083∈X
  · exact n3205 c (admitChoice h (req 2079620083 hp) (FermatRank56Midwindow.kill2079620083 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3220 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3221 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set46 FermatRank56Midwindow.set574) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3203 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set46 FermatRank56Midwindow.set575) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1073758207∈X
  · exact n3204 c (admitChoice h (req 1073758207 hp) (FermatRank56Midwindow.kill1073758207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3221 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2933 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set46 FermatRank56Midwindow.set613) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1073733343∈X
  · exact n2934 c (admitChoice h (req 1073733343 hp) (FermatRank56Midwindow.kill1073733343 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3203 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3222 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set40 FermatRank56Midwindow.set614) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2932 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set40 FermatRank56Midwindow.set615) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:395133181∈X
  · exact n2933 c (admitChoice h (req 395133181 hp) (FermatRank56Midwindow.kill395133181 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3222 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3223 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set32 FermatRank56Midwindow.set612) : False:=by
  exact c.finish FermatRank56Midwindow.set32 FermatRank56Midwindow.set612 h 1073733343 42 2003593843420098385220268792562489229312 1001796932248804084609251885509708079709 [3992451820,4275945979,4620436037,5047980624,5592732720,6310545184,7299459674,8748814608,11077761836,15435837092,26521853303,112636240804]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2931 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set32 FermatRank56Midwindow.set615) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:197566591∈X
  · exact n2932 c (admitChoice h (req 197566591 hp) (FermatRank56Midwindow.kill197566591 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3223 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3224 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set20 FermatRank56Midwindow.set769) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2930 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set20 FermatRank56Midwindow.set770) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:116917561∈X
  · exact n2931 c (admitChoice h (req 116917561 hp) (FermatRank56Midwindow.kill116917561 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3224 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2820 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set20 FermatRank56Midwindow.set771) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:116916223∈X
  · exact n2821 c (admitChoice h (req 116916223 hp) (FermatRank56Midwindow.kill116916223 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2930 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3225 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set19 FermatRank56Midwindow.set772) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2819 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set19 FermatRank56Midwindow.set773) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:33554167∈X
  · exact n2820 c (admitChoice h (req 33554167 hp) (FermatRank56Midwindow.kill33554167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3225 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3226 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set16 FermatRank56Midwindow.set777) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2818 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set16 FermatRank56Midwindow.set778) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:16777183∈X
  · exact n2819 c (admitChoice h (req 16777183 hp) (FermatRank56Midwindow.kill16777183 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3226 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3227 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set13 FermatRank56Midwindow.set768) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2817 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set13 FermatRank56Midwindow.set778) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:12347911∈X
  · exact n2818 c (admitChoice h (req 12347911 hp) (FermatRank56Midwindow.kill12347911 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3227 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3228 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set9 FermatRank56Midwindow.set780) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2816 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set9 FermatRank56Midwindow.set781) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4194271∈X
  · exact n2817 c (admitChoice h (req 4194271 hp) (FermatRank56Midwindow.kill4194271 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3228 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n18 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set9 FermatRank56Midwindow.set1026) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:3086977∈X
  · exact n19 c (admitChoice h (req 3086977 hp) (FermatRank56Midwindow.kill3086977 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2816 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n16 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set9 FermatRank56Midwindow.set1027) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1048573∈X
  · exact n17 c (admitChoice h (req 1048573 hp) (FermatRank56Midwindow.kill1048573 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n18 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n14 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set9 FermatRank56Midwindow.set1028) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1015423∈X
  · exact n15 c (admitChoice h (req 1015423 hp) (FermatRank56Midwindow.kill1015423 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n16 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3229 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set7 FermatRank56Midwindow.set982) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n13 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set7 FermatRank56Midwindow.set1028) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:524287∈X
  · exact n14 c (admitChoice h (req 524287 hp) (FermatRank56Midwindow.kill524287 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3229 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3230 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set5 FermatRank56Midwindow.set871) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n12 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set5 FermatRank56Midwindow.set1028) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:262147∈X
  · exact n13 c (admitChoice h (req 262147 hp) (FermatRank56Midwindow.kill262147 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3230 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3231 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set2 FermatRank56Midwindow.set1029) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n11 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set2 FermatRank56Midwindow.set1031) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:155383∈X
  · exact n12 c (admitChoice h (req 155383 hp) (FermatRank56Midwindow.kill155383 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3231 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3232 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set0 FermatRank56Midwindow.set1030) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n10 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set0 FermatRank56Midwindow.set1031) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:131071∈X
  · exact n11 c (admitChoice h (req 131071 hp) (FermatRank56Midwindow.kill131071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n3232 c (exclude h req hp (by decide +kernel))

end FermatRank60Midwindow
#print axioms FermatRank60Midwindow.n10
