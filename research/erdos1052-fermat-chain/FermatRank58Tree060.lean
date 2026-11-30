import BinaryChildSieveSets01
import BinaryChildSieveSets02
import BinaryChildSieveSets26
import BinaryChildSieveSets27
import BinaryRank56Clash04
import BinaryRank56Clash05
import BinaryRank56Sets03
import BinaryRank56Sets13
import FermatRank58Context
import FermatRank58Tree059

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank58Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n988 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s48 FermatWindowSuccessorSieve.s1084) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n986 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s48 FermatWindowSuccessorSieve.s1087) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact n987 c (admitChoice h (req 17180131327 hp) (FermatRank56Midwindow.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n988 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n984 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s48 FermatRank56Midwindow.set551) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:16636960663∈X
  · exact n985 c (admitChoice h (req 16636960663 hp) (FermatRank56Midwindow.kill16636960663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n986 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n991 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s106 FermatWindowSuccessorSieve.s1088) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s106 FermatWindowSuccessorSieve.s1088 h 104305248334 32 33676157410733687316236138409675793362900894550811828827630009013797750437169571299328 16838078705528274448747735034572736339663625283623900191210351504402415269832705669613 [3337767946717,3778053349025831196225536]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n992 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s62 FermatWindowSuccessorSieve.s1085) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s62 FermatWindowSuccessorSieve.s1085 h 34360786951 33 1960180441452658452939862091005070189117758911162371577165047909335617765376 980090220792773480569549026624430549072928241162792375155768301677454067219 [486768611137,827064107007,3233163181598]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n990 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s62 FermatWindowSuccessorSieve.s1088) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact n991 c (admitChoice h (req 17180131327 hp) (FermatRank56Midwindow.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n992 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n993 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set125 FermatWindowSuccessorSieve.s1086) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n989 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set125 FermatWindowSuccessorSieve.s1088) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:16636960663∈X
  · exact n990 c (admitChoice h (req 16636960663 hp) (FermatRank56Midwindow.kill16636960663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n993 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n983 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set125 FermatRank56Midwindow.set551) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:12644257663∈X
  · exact n984 c (admitChoice h (req 12644257663 hp) (FermatRank56Midwindow.kill12644257663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n989 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n981 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set125 FermatRank56Midwindow.set554) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:5091590143∈X
  · exact n982 c (admitChoice h (req 5091590143 hp) (FermatRank56Midwindow.kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n983 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n997 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s75 FermatRank56Midwindow.set542) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s75 FermatRank56Midwindow.set542 h 39790657031 32 1914209503837071287793935850349031724118231995886167827922594354295734272 957104751942589148497068987383974906585266402240800554393062266522861029 [1273301025000,66826853195549295597400]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n999 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s99 FermatWindowSuccessorSieve.s1075) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s99 FermatWindowSuccessorSieve.s1075 h 36993347174 32 4110796333153325579899737663875464957248686336061989877794834553159009467893809152 2055398166632224082010157253593471460423269653768461359429659377886624265868013703 [1183787109573,51695112511380731079312]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1000 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s52 FermatWindowSuccessorSieve.s1070) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s52 FermatWindowSuccessorSieve.s1070 h 34360786951 33 239276187979633910974241981293628965514778999485770978490324294286966784 119638094000014746337227300613723152619488102110272149226956801474432889 [387148271623,570047042313,1146756084901]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n998 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s52 FermatWindowSuccessorSieve.s1075) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact n999 c (admitChoice h (req 17180131327 hp) (FermatRank56Midwindow.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1000 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n996 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s52 FermatRank56Midwindow.set542) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:16636960663∈X
  · exact n997 c (admitChoice h (req 16636960663 hp) (FermatRank56Midwindow.kill16636960663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n998 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1001 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set142 FermatWindowSuccessorSieve.s1077) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)

end FermatRank58Midwindow
#print axioms FermatRank58Midwindow.n1001
