import BinaryChildSieveSets00
import BinaryChildSieveSets18
import BinaryChildSieveSets19
import BinaryChildSieveSets29
import BinaryRank56Clash02
import BinaryRank56Clash03
import BinaryRank56Clash04
import BinaryRank56Sets00
import BinaryRank56Sets01
import BinaryRank56Sets02
import BinaryRank56Sets14
import BinaryRank56Sets15
import FermatRank58Context
import FermatRank58Tree057
import FermatRank58Tree064
import FermatRank58Tree065

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank58Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1081 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s19 FermatWindowSuccessorSieve.s757) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s19 FermatWindowSuccessorSieve.s757 h 12644257663 34 29909523497454238871780247661703620689347374935721372311290536785870848 14954761753833809638473801813183413899184200395618487594806692795898439 [99567798213,125767668431,174575961228,297464797494]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1077 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s19 FermatWindowSuccessorSieve.s761) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:5091590143∈X
  · exact n1078 c (admitChoice h (req 5091590143 hp) (FermatRank56Midwindow.kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1081 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1082 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s6 FermatWindowSuccessorSieve.s759) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1076 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s6 FermatWindowSuccessorSieve.s761) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4295032831∈X
  · exact n1077 c (admitChoice h (req 4295032831 hp) (FermatRank56Midwindow.kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1082 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1083 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set81 FermatWindowSuccessorSieve.s1161) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1075 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set81 FermatRank56Midwindow.set594) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:3741361951∈X
  · exact n1076 c (admitChoice h (req 3741361951 hp) (FermatRank56Midwindow.kill3741361951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1083 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1047 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set81 FermatRank56Midwindow.set597) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:3161065447∈X
  · exact n1048 c (admitChoice h (req 3161065447 hp) (FermatRank56Midwindow.kill3161065447 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1075 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1084 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set51 FermatRank56Midwindow.set595) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1046 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set51 FermatRank56Midwindow.set597) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:2147483647∈X
  · exact n1047 c (admitChoice h (req 2147483647 hp) (FermatRank56Midwindow.kill2147483647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1084 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n946 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set51 FermatRank56Midwindow.set599) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:2079620083∈X
  · exact n947 c (admitChoice h (req 2079620083 hp) (FermatRank56Midwindow.kill2079620083 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1046 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n880 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set51 FermatRank56Midwindow.set600) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1073758207∈X
  · exact n881 c (admitChoice h (req 1073758207 hp) (FermatRank56Midwindow.kill1073758207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n946 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1085 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set47 FermatRank56Midwindow.set601) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n879 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set47 FermatRank56Midwindow.set603) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:536866807∈X
  · exact n880 c (admitChoice h (req 536866807 hp) (FermatRank56Midwindow.kill536866807 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1085 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1086 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set42 FermatRank56Midwindow.set604) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n878 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set42 FermatRank56Midwindow.set605) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:395133181∈X
  · exact n879 c (admitChoice h (req 395133181 hp) (FermatRank56Midwindow.kill395133181 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1086 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1087 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set35 FermatRank56Midwindow.set602) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)

end FermatRank58Midwindow
#print axioms FermatRank58Midwindow.n1087
