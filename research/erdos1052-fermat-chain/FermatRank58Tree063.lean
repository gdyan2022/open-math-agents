import BinaryChildSieveSets00
import BinaryChildSieveSets01
import BinaryChildSieveSets15
import BinaryChildSieveSets16
import BinaryChildSieveSets26
import BinaryChildSieveSets27
import BinaryRank56Clash04
import BinaryRank56Clash05
import BinaryRank56Sets01
import BinaryRank56Sets02
import BinaryRank56Sets13
import FermatRank58Context
import FermatRank58Tree062

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank58Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1030 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s35 FermatWindowSuccessorSieve.s1078) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:16636960663∈X
  · exact n1031 c (admitChoice h (req 16636960663 hp) (FermatRank56Midwindow.kill16636960663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1032 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1028 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s35 FermatWindowSuccessorSieve.s1079) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:12644257663∈X
  · exact n1029 c (admitChoice h (req 12644257663 hp) (FermatRank56Midwindow.kill12644257663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1030 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1035 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s13 FermatWindowSuccessorSieve.s1089) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s13 FermatWindowSuccessorSieve.s1089 h 12644257663 34 912780147722297558998624836562699726371913641301156756079312371712 456390073987666225552763649031291231874466409719137450619279680659 [122649191867,166560572657,268819833500,775939828417]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1027 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s13 FermatRank56Midwindow.set555) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:5091590143∈X
  · exact n1028 c (admitChoice h (req 5091590143 hp) (FermatRank56Midwindow.kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1035 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1036 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set98 FermatWindowSuccessorSieve.s1090) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1026 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set98 FermatRank56Midwindow.set555) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4295032831∈X
  · exact n1027 c (admitChoice h (req 4295032831 hp) (FermatRank56Midwindow.kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1036 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1004 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set98 FermatRank56Midwindow.set559) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:3741361951∈X
  · exact n1005 c (admitChoice h (req 3741361951 hp) (FermatRank56Midwindow.kill3741361951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1026 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1041 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s57 FermatWindowSuccessorSieve.s621) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s57 FermatWindowSuccessorSieve.s621 h 19688717218 32 15313909698848894163592672585977110852482491493456027946601936791684513792 7656954849813347728037964738361136672986303566357013448805630738772284127 [630038950981,14405036297224525484505]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1042 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s39 FermatWindowSuccessorSieve.s619) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s39 FermatWindowSuccessorSieve.s619 h 16636960663 33 119639919522256985653067754577946178535019464792625218332827631185035264 59819959768897777287348746804342494910335727519671220370313933956806527 [254085003880,458645496004,3207937570127]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1040 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s39 FermatWindowSuccessorSieve.s621) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:12644257663∈X
  · exact n1041 c (admitChoice h (req 12644257663 hp) (FermatRank56Midwindow.kill12644257663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1042 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1043 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s17 FermatWindowSuccessorSieve.s648) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s17 FermatWindowSuccessorSieve.s648 h 12644257663 34 3651120590889190235994499346250798905487654565204627024317249486848 1825560296040239099080232138924374118981928500679217619186220896887 [104204947983,133499029833,190356624544,348243239775]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1039 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s17 FermatWindowSuccessorSieve.s652) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:5091590143∈X
  · exact n1040 c (admitChoice h (req 5091590143 hp) (FermatRank56Midwindow.kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1043 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1044 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s4 FermatWindowSuccessorSieve.s650) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1038 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s4 FermatWindowSuccessorSieve.s652) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4295032831∈X
  · exact n1039 c (admitChoice h (req 4295032831 hp) (FermatRank56Midwindow.kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1044 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1045 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set69 FermatWindowSuccessorSieve.s1091) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1037 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set69 FermatRank56Midwindow.set557) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:3741361951∈X
  · exact n1038 c (admitChoice h (req 3741361951 hp) (FermatRank56Midwindow.kill3741361951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1045 c (exclude h req hp (by decide +kernel))

end FermatRank58Midwindow
#print axioms FermatRank58Midwindow.n1037
