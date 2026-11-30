import BinaryChildSieveSets04
import BinaryChildSieveSets05
import BinaryChildSieveSets06
import BinaryChildSieveSets07
import BinaryChildSieveSets08
import BinaryChildSieveSets10
import BinaryChildSieveSets11
import BinaryChildSieveSets13
import BinaryChildSieveSets19
import BinaryChildSieveSets20
import BinaryChildSieveSets21
import BinaryChildSieveSets22
import BinaryChildSieveSets23
import BinaryRank56Clash03
import BinaryRank56Clash04
import BinaryRank56Clash08
import BinaryRank56Clash09
import BinaryRank56Clash10
import BinaryRank56Clash11
import BinaryRank56Sets01
import BinaryRank56Sets03
import BinaryRank56Sets11
import BinaryRank56Sets22
import BinaryRank56Sets24
import BinaryRank56Sets25
import FermatMiddleSixteen
import FermatOrdinaryCountContext
import FermatRank64NineGate
import FermatRank64Sets00
import FermatRank64Sets05
import FermatRank64Sets07
import FermatRank64Tree029
import FermatRank64Tree150
import FermatRank64Tree155

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank64Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4830 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set155 FermatRank56Midwindow.set903) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:7482723967∈X
  · exact n4831 c card cover (admitChoice h (req 7482723967 hp) (FermatRank56Midwindow.kill7482723967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5016 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5017 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set121 FermatRank56Midwindow.set974) : False:=by
  exact FermatRank64NineGate.excluded cover h (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4829 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set121 FermatRank56Midwindow.set976) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:5091590143∈X
  · exact n4830 c card cover (admitChoice h (req 5091590143 hp) (FermatRank56Midwindow.kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5017 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5018 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set67 FermatRank56Midwindow.set975) : False:=by
  exact FermatRank64NineGate.excluded cover h (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4828 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set67 FermatRank56Midwindow.set976) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4295032831∈X
  · exact n4829 c card cover (admitChoice h (req 4295032831 hp) (FermatRank56Midwindow.kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5018 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n956 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set67 FermatRank56Midwindow.set979) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:2147483647∈X
  · exact n957 c card cover (admitChoice h (req 2147483647 hp) (FermatRank56Midwindow.kill2147483647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4828 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5019 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set48 FermatRank56Midwindow.set1000) : False:=by
  exact FermatRank64NineGate.excluded cover h (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n955 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set48 FermatRank56Midwindow.set1001) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:2079620083∈X
  · exact n956 c card cover (admitChoice h (req 2079620083 hp) (FermatRank56Midwindow.kill2079620083 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5019 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n953 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set48 FermatRank56Midwindow.set1002) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1108813087∈X
  · exact n954 c card cover (admitChoice h (req 1108813087 hp) (FermatRank56Midwindow.kill1108813087 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n955 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n463 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set48 FermatRank56Midwindow.set1014) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1073758207∈X
  · exact n464 c card cover (admitChoice h (req 1073758207 hp) (FermatRank56Midwindow.kill1073758207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n953 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5025 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set128 FermatRank56Midwindow.set477) : False:=by
  exact FermatRank64NineGate.excluded cover h (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5032 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s178 FermatWindowSuccessorSieve.s907) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5034 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s181 FermatWindowSuccessorSieve.s923) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5037 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s194 FermatWindowSuccessorSieve.s875) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5039 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s209 FermatWindowSuccessorSieve.s878) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5041 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s221 FermatWindowSuccessorSieve.s877) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5043 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s240 FermatWindowSuccessorSieve.s876) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5045 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s315 FermatWindowSuccessorSieve.s840) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5050 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab8 lab448) : False:=by
  exact c.finish lab8 lab448 h 281474439839743 33 19448460152671485559532536269785196723010527691066997846401481029698793564812709730486690893656074911560331782184614487563505275683533200818176 9724230076335968104600771901192119757940516418808397486801581601449231290043892994461171841648754249015516129001641786467022863053608274051967 [1424164332466082,1631091639460141,1929535557691403,2397444917836341]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5051 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s525 lab617) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s525 lab617 h 207163124531071 34 579609279414161609397308119231021306604460707040637667369886667421424197101971797063550081660034504877338760560292437301978626122579968 289804639707090317736692287628374329432655337338501777100816388023110877971980763585628380542066670700094509020882370781328040174491393 [1035774030382879,1178631254071971,1381008935006856,1689893531519273,2219388468524209]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5049 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s525 FermatWindowSuccessorSieve.s828) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n5050 c card cover (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5051 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5052 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s471 FermatWindowSuccessorSieve.s827) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5048 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s471 FermatWindowSuccessorSieve.s828) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369817919487∈X
  · exact n5049 c card cover (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5052 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5053 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s356 FermatWindowSuccessorSieve.s786) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5047 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s356 FermatWindowSuccessorSieve.s828) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369549481983∈X
  · exact n5048 c card cover (admitChoice h (req 70369549481983 hp) (FermatRank56Midwindow.kill70369549481983 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5053 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5055 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s403 FermatWindowSuccessorSieve.s829) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5056 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s188 FermatWindowSuccessorSieve.s832) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s188 FermatWindowSuccessorSieve.s832 h 70369549481983 37 1917736972804955306513930055145403610430845500185324522201306926015389022284070457312218907129000037584381935616 958868486402573409556502421943953581479218495615419672586040259276929136207745734692126448109665196841110196999 [370504438541303,420299735682233,489904696954613,594075585249624,767065774732857,1110710389868582,2123331540606395,77119580063387704]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5054 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s188 FermatWindowSuccessorSieve.s834) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:51791682765247∈X
  · exact n5055 c card cover (admitChoice h (req 51791682765247 hp) (FermatRank56Midwindow.kill51791682765247 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5056 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5046 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s188 FermatWindowSuccessorSieve.s835) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:25895446249471∈X
  · exact n5047 c card cover (admitChoice h (req 25895446249471 hp) (FermatRank56Midwindow.kill25895446249471 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5054 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5044 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s188 FermatWindowSuccessorSieve.s841) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:6473861562367∈X
  · exact n5045 c card cover (admitChoice h (req 6473861562367 hp) (FermatRank56Midwindow.kill6473861562367 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5046 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5042 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s188 FermatWindowSuccessorSieve.s876) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4764716586241∈X
  · exact n5043 c card cover (admitChoice h (req 4764716586241 hp) (FermatRank56Midwindow.kill4764716586241 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5044 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5040 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s188 FermatWindowSuccessorSieve.s877) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4398180729727∈X
  · exact n5041 c card cover (admitChoice h (req 4398180729727 hp) (FermatRank56Midwindow.kill4398180729727 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5042 c card cover (exclude h req hp (by decide +kernel))

end FermatRank64Midwindow
#print axioms FermatRank64Midwindow.n5040
