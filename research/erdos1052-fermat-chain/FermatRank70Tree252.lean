import BinaryChildSieveClash00
import BinaryChildSieveClash01
import BinaryChildSieveSets04
import BinaryChildSieveSets05
import BinaryChildSieveSets06
import BinaryChildSieveSets07
import BinaryChildSieveSets08
import BinaryChildSieveSets18
import BinaryChildSieveSets19
import BinaryChildSieveSets29
import BinaryRank56Clash08
import BinaryRank56Clash09
import BinaryRank56Clash10
import BinaryRank56Clash11
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank60Clash01
import FermatRank62Sets14
import FermatRank64NineGate
import FermatRank70Sets02
import FermatRank70Tree249
import FermatRank70Tree250
import FermatRank70Tree251

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank70Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8102 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s298 lab230) : False:=by
  exact _c.finish FermatWindowSuccessorSieve.s298 lab230 h 802455168387583 41 2507146027747175694968839189120360328344752364598627454082782837432157914668900982347073882947584 1253573013873610143045806715266840249273487156133837156283771024890655403224950073831900157680821 [2305234332359435,2418462301298351,2550143095863068,2705187797958411,2890419875687862,3115606435624826,3395237468026772,3751773084846104,4221997094844360,4870601293671003,5822848120435986,7357125322518389]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8100 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s298 FermatRank62Midwindow.lab1123) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:609883723038847∈X
  · exact n8101 _c _card _cover (admitChoice h (req 609883723038847 hp) (FermatRank60Midwindow.kill609883723038847 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8102 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8084 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s298 FermatRank62Midwindow.lab1127) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:70369817919487∈X
  · exact n8085 _c _card _cover (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8100 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8052 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s298 FermatRank62Midwindow.lab1128) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:70369549481983∈X
  · exact n8053 _c _card _cover (admitChoice h (req 70369549481983 hp) (FermatRank56Midwindow.kill70369549481983 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8084 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8032 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s298 FermatWindowSuccessorSieve.s764) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:70368206127103∈X
  · exact n8033 _c _card _cover (admitChoice h (req 70368206127103 hp) (FermatRank56Midwindow.kill70368206127103 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8052 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8030 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s298 FermatWindowSuccessorSieve.s769) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:10427556104353∈X
  · exact n8031 _c _card _cover (admitChoice h (req 10427556104353 hp) (FermatWindowSuccessorSieve.kill10427556104353 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8032 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8104 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s337 FermatWindowSuccessorSieve.s766) : False:=by
  exact lower_fail h _c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8105 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s262 FermatWindowSuccessorSieve.s771) : False:=by
  exact lower_fail h _c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8103 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s262 FermatWindowSuccessorSieve.s774) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:7674622441183∈X
  · exact n8104 _c _card _cover (admitChoice h (req 7674622441183 hp) (FermatRank56Midwindow.kill7674622441183 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8105 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8029 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s262 FermatWindowSuccessorSieve.s777) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:5213778052177∈X
  · exact n8030 _c _card _cover (admitChoice h (req 5213778052177 hp) (FermatWindowSuccessorSieve.kill5213778052177 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8103 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8107 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s282 FermatWindowSuccessorSieve.s728) : False:=by
  exact lower_fail h _c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8108 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s220 FermatWindowSuccessorSieve.s732) : False:=by
  exact lower_fail h _c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8106 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s220 FermatWindowSuccessorSieve.s736) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:5213778052177∈X
  · exact n8107 _c _card _cover (admitChoice h (req 5213778052177 hp) (FermatWindowSuccessorSieve.kill5213778052177 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8108 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8028 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s220 FermatWindowSuccessorSieve.s777) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:4764716586241∈X
  · exact n8029 _c _card _cover (admitChoice h (req 4764716586241 hp) (FermatRank56Midwindow.kill4764716586241 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8106 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8111 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s289 FermatWindowSuccessorSieve.s767) : False:=by
  exact lower_fail h _c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8112 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s239 FermatWindowSuccessorSieve.s772) : False:=by
  exact lower_fail h _c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8110 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s239 FermatWindowSuccessorSieve.s775) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:5213778052177∈X
  · exact n8111 _c _card _cover (admitChoice h (req 5213778052177 hp) (FermatWindowSuccessorSieve.kill5213778052177 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8112 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8113 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s187 FermatWindowSuccessorSieve.s734) : False:=by
  exact lower_fail h _c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8109 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s187 FermatWindowSuccessorSieve.s775) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:4764716586241∈X
  · exact n8110 _c _card _cover (admitChoice h (req 4764716586241 hp) (FermatRank56Midwindow.kill4764716586241 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8113 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8027 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s187 FermatWindowSuccessorSieve.s777) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:4398180729727∈X
  · exact n8028 _c _card _cover (admitChoice h (req 4398180729727 hp) (FermatRank56Midwindow.kill4398180729727 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8109 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n7919 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s187 FermatWindowSuccessorSieve.s778) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:4398113619967∈X
  · exact n7920 _c _card _cover (admitChoice h (req 4398113619967 hp) (FermatRank56Midwindow.kill4398113619967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8027 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8119 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s302 FermatWindowSuccessorSieve.s722) : False:=by
  exact lower_fail h _c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8120 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s299 FermatWindowSuccessorSieve.s1178) : False:=by
  exact lower_fail h _c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8118 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s299 FermatWindowSuccessorSieve.s1181) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:6269181003031∈X
  · exact n8119 _c _card _cover (admitChoice h (req 6269181003031 hp) (FermatWindowSuccessorSieve.kill6269181003031 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8120 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8121 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s267 FermatWindowSuccessorSieve.s1186) : False:=by
  exact lower_fail h _c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8117 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s267 FermatWindowSuccessorSieve.s1191) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:5213778052177∈X
  · exact n8118 _c _card _cover (admitChoice h (req 5213778052177 hp) (FermatWindowSuccessorSieve.kill5213778052177 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8121 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8123 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s284 FermatWindowSuccessorSieve.s1173) : False:=by
  exact lower_fail h _c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8124 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s226 FermatWindowSuccessorSieve.s1174) : False:=by
  exact lower_fail h _c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8122 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s226 FermatWindowSuccessorSieve.s1177) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:5213778052177∈X
  · exact n8123 _c _card _cover (admitChoice h (req 5213778052177 hp) (FermatWindowSuccessorSieve.kill5213778052177 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8124 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8116 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s226 FermatWindowSuccessorSieve.s1191) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:4764716586241∈X
  · exact n8117 _c _card _cover (admitChoice h (req 4764716586241 hp) (FermatRank56Midwindow.kill4764716586241 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8122 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8127 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s292 FermatWindowSuccessorSieve.s1179) : False:=by
  exact lower_fail h _c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8128 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 68 3536 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s247 FermatWindowSuccessorSieve.s1184) : False:=by
  exact lower_fail h _c.low nonnegative (by decide +kernel)

end FermatRank70Midwindow
#print axioms FermatRank70Midwindow.n8128
