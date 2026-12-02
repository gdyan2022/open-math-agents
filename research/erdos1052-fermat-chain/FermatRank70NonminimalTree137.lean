import BinaryChildSieveSets00
import BinaryChildSieveSets28
import BinaryChildSieveSets29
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
import FermatMiddleSixteen
import FermatRank64NineGate
import FermatRank70NonminimalTree000
import FermatRank70NonminimalTree127
import FermatRank70NonminimalTree136
import FermatVariableOrdinaryContext

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank70Nonminimal
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4389 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s0 FermatWindowSuccessorSieve.s1143) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:2147483647∈X
  · exact n4390 _c _card _cover (admitChoice h (req 2147483647 hp) (FermatRank56Midwindow.kill2147483647 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4403 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4404 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set53 FermatWindowSuccessorSieve.s1172) : False:=by
  exact lower_fail h _c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4388 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set53 FermatRank56Midwindow.set610) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:2079620083∈X
  · exact n4389 _c _card _cover (admitChoice h (req 2079620083 hp) (FermatRank56Midwindow.kill2079620083 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4404 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4108 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set53 FermatRank56Midwindow.set611) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1073758207∈X
  · exact n4109 _c _card _cover (admitChoice h (req 1073758207 hp) (FermatRank56Midwindow.kill1073758207 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4388 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4405 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set46 FermatRank56Midwindow.set575) : False:=by
  exact FermatRank64NineGate.excluded _cover h (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4107 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set46 FermatRank56Midwindow.set613) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1073733343∈X
  · exact n4108 _c _card _cover (admitChoice h (req 1073733343 hp) (FermatRank56Midwindow.kill1073733343 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4405 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4406 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set40 FermatRank56Midwindow.set614) : False:=by
  exact FermatRank64NineGate.excluded _cover h (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4106 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set40 FermatRank56Midwindow.set615) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:395133181∈X
  · exact n4107 _c _card _cover (admitChoice h (req 395133181 hp) (FermatRank56Midwindow.kill395133181 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4406 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4407 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set32 FermatRank56Midwindow.set612) : False:=by
  exact FermatRank64NineGate.excluded _cover h (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4105 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set32 FermatRank56Midwindow.set615) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:197566591∈X
  · exact n4106 _c _card _cover (admitChoice h (req 197566591 hp) (FermatRank56Midwindow.kill197566591 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4407 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4408 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set20 FermatRank56Midwindow.set769) : False:=by
  exact FermatRank64NineGate.excluded _cover h (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4104 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set20 FermatRank56Midwindow.set770) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:116917561∈X
  · exact n4105 _c _card _cover (admitChoice h (req 116917561 hp) (FermatRank56Midwindow.kill116917561 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4408 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4102 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set20 FermatRank56Midwindow.set771) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:116916223∈X
  · exact n4103 _c _card _cover (admitChoice h (req 116916223 hp) (FermatRank56Midwindow.kill116916223 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4104 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4409 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set19 FermatRank56Midwindow.set772) : False:=by
  exact FermatRank64NineGate.excluded _cover h (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4101 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set19 FermatRank56Midwindow.set773) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:33554167∈X
  · exact n4102 _c _card _cover (admitChoice h (req 33554167 hp) (FermatRank56Midwindow.kill33554167 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4409 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4410 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set16 FermatRank56Midwindow.set777) : False:=by
  exact FermatRank64NineGate.excluded _cover h (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4100 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set16 FermatRank56Midwindow.set778) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:16777183∈X
  · exact n4101 _c _card _cover (admitChoice h (req 16777183 hp) (FermatRank56Midwindow.kill16777183 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4410 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4411 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set13 FermatRank56Midwindow.set768) : False:=by
  exact FermatRank64NineGate.excluded _cover h (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4099 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set13 FermatRank56Midwindow.set778) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:12347911∈X
  · exact n4100 _c _card _cover (admitChoice h (req 12347911 hp) (FermatRank56Midwindow.kill12347911 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4411 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4412 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set9 FermatRank56Midwindow.set780) : False:=by
  exact FermatRank64NineGate.excluded _cover h (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4098 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set9 FermatRank56Midwindow.set781) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:4194271∈X
  · exact n4099 _c _card _cover (admitChoice h (req 4194271 hp) (FermatRank56Midwindow.kill4194271 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4412 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n10 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set9 FermatRank56Midwindow.set1026) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:3086977∈X
  · exact n11 _c _card _cover (admitChoice h (req 3086977 hp) (FermatRank56Midwindow.kill3086977 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4098 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n8 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set9 FermatRank56Midwindow.set1027) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1048573∈X
  · exact n9 _c _card _cover (admitChoice h (req 1048573 hp) (FermatRank56Midwindow.kill1048573 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n10 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set9 FermatRank56Midwindow.set1028) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1015423∈X
  · exact n7 _c _card _cover (admitChoice h (req 1015423 hp) (FermatRank56Midwindow.kill1015423 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n8 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4413 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set7 FermatRank56Midwindow.set982) : False:=by
  exact FermatRank64NineGate.excluded _cover h (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set7 FermatRank56Midwindow.set1028) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:524287∈X
  · exact n6 _c _card _cover (admitChoice h (req 524287 hp) (FermatRank56Midwindow.kill524287 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4413 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4414 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set5 FermatRank56Midwindow.set871) : False:=by
  exact FermatRank64NineGate.excluded _cover h (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set5 FermatRank56Midwindow.set1028) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:262147∈X
  · exact n5 _c _card _cover (admitChoice h (req 262147 hp) (FermatRank56Midwindow.kill262147 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4414 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4415 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set2 FermatRank56Midwindow.set1029) : False:=by
  exact FermatRank64NineGate.excluded _cover h (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n3 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set2 FermatRank56Midwindow.set1031) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:155383∈X
  · exact n4 _c _card _cover (admitChoice h (req 155383 hp) (FermatRank56Midwindow.kill155383 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4415 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n4416 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set0 FermatRank56Midwindow.set1030) : False:=by
  exact FermatRank64NineGate.excluded _cover h (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set0 FermatRank56Midwindow.set1031) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:131071∈X
  · exact n3 _c _card _cover (admitChoice h (req 131071 hp) (FermatRank56Midwindow.kill131071 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n4416 _c _card _cover (exclude h req hp (by decide +kernel))

end FermatRank70Nonminimal
#print axioms FermatRank70Nonminimal.n2
