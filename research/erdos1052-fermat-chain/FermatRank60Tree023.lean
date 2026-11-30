import BinaryChildSieveSets08
import BinaryChildSieveSets09
import BinaryChildSieveSets10
import BinaryChildSieveSets11
import BinaryChildSieveSets21
import BinaryChildSieveSets25
import BinaryChildSieveSets30
import BinaryChildSieveSets32
import BinaryRank56Clash05
import BinaryRank56Clash12
import BinaryRank56Sets04
import BinaryRank56Sets05
import BinaryRank56Sets06
import BinaryRank56Sets07
import BinaryRank56Sets08
import BinaryRank56Sets10
import BinaryRank56Sets13
import BinaryRank56Sets17
import BinaryRank56Sets20
import BinaryRank56Sets21
import FermatRank60Context
import FermatRank60Sets00
import FermatRank60Sets01
import FermatRank60Sets02
import FermatRank60Sets03
import FermatRank60Sets04
import FermatRank60Sets05
import FermatRank60Sets06
import FermatRank60Sets09
import FermatRank60Sets10
import FermatRank60Sets13
import FermatRank60Sets16
import FermatRank60Sets17
import FermatRank60Tree022

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank60Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n763 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set193 FermatRank56Midwindow.set687) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n766 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set253 FermatRank56Midwindow.set686) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n767 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set205 FermatRank56Midwindow.set684) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n765 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set205 FermatRank56Midwindow.set686) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact n766 c (admitChoice h (req 34360786951 hp) (FermatRank56Midwindow.kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n767 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n768 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set160 FermatRank56Midwindow.set685) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n764 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set160 FermatRank56Midwindow.set686) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:25288523647∈X
  · exact n765 c (admitChoice h (req 25288523647 hp) (FermatRank56Midwindow.kill25288523647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n768 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n762 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set160 FermatRank56Midwindow.set687) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact n763 c (admitChoice h (req 17180131327 hp) (FermatRank56Midwindow.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n764 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n760 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set160 FermatRank56Midwindow.set688) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:16636960663∈X
  · exact n761 c (admitChoice h (req 16636960663 hp) (FermatRank56Midwindow.kill16636960663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n762 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n774 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set265 FermatRank56Midwindow.set850) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n776 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set282 FermatRank56Midwindow.set529) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n778 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set296 FermatRank56Midwindow.set418) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n780 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set310 FermatRank56Midwindow.set825) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n782 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set323 FermatRank56Midwindow.set824) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n784 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set326 FermatRank56Midwindow.set827) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n786 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set336 FermatRank56Midwindow.set826) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n789 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s341 FermatWindowSuccessorSieve.s1309) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n791 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s373 FermatWindowSuccessorSieve.s842) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n793 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s386 FermatWindowSuccessorSieve.s1033) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n796 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s479 FermatWindowSuccessorSieve.s1225) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n798 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab42 FermatWindowSuccessorSieve.s1220) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n800 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab103 lab1078) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n802 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab201 lab1387) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n804 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab238 lab857) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n806 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab296 lab1068) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n808 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab336 lab1401) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n810 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab367 lab864) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n812 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab419 lab1388) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n815 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab539 lab1083) : False:=by
  exact c.finish lab539 lab1083 h 1929828844824406 32 1785949979398491433314632852445461467334753309743129799509744031735244978635034942995925085239973511168 892974989699246179379693125124895069259410148014421541826005013817048842205068610612144740242672032207 [61754523034381004,186206452339872604735438538955736]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n816 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab496 lab1057) : False:=by
  exact c.finish lab496 lab1057 h 1219767446077951 33 3488183553512678580692642289932541928388190058092050389667468811982900348896552623038916182109323264 1744091776756342298833381976700322061335109181347271254306297710740173785920020799746094286179068239 [19130887874600825,35354008626386959,363413263654973394]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n814 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab496 lab1083) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:828652498124287∈X
  · exact n815 c (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n816 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n818 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab528 lab783) : False:=by
  exact c.finish lab528 lab783 h 1219767446077951 33 13952734214050714322770569159730167713552760232368201558669875247931601395586210492155664728437293056 6976367107025370441162592048811206497272034695546711882995697221926744667484933080963518186570603601 [17336142707931894,29528215939323375,117477276541075812]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n819 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s435 lab1343) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s435 lab1343 h 1219767446077951 34 27251434011817801411661267890097983815532734828844143669277100093616408975754317367491532672729088 13625717005908943086117709796066240696991531422192557230456818496665835967435464193677283822804177 [10931364796367446,14407411998134498,21758948566874479,47631420689246356]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatRank60Midwindow
#print axioms FermatRank60Midwindow.n819
