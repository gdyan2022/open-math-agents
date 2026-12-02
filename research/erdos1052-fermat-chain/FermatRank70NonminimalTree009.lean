import BinaryChildSieveSets04
import BinaryChildSieveSets09
import BinaryChildSieveSets19
import BinaryChildSieveSets30
import BinaryRank56Clash03
import BinaryRank56Clash04
import BinaryRank56Clash05
import BinaryRank56Clash06
import BinaryRank56Clash07
import BinaryRank56Clash08
import BinaryRank56Clash09
import BinaryRank56Sets01
import BinaryRank56Sets02
import BinaryRank56Sets04
import BinaryRank56Sets05
import BinaryRank56Sets06
import BinaryRank56Sets07
import BinaryRank56Sets08
import BinaryRank56Sets19
import BinaryRank56Sets20
import BinaryRank56Sets23
import BinaryRank56Sets24
import FermatMiddleSixteen
import FermatRank64NineGate
import FermatRank70NonminimalTree000
import FermatRank70NonminimalTree002
import FermatRank70NonminimalTree003
import FermatRank70NonminimalTree008
import FermatVariableOrdinaryContext

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank70Nonminimal
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n329 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s377 FermatWindowSuccessorSieve.s782) : False:=by
  exact lower_fail h _c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n330 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set353 FermatWindowSuccessorSieve.s1211) : False:=by
  exact _c.finish FermatRank56Midwindow.set353 FermatWindowSuccessorSieve.s1211 h 61299643920583 45 612096198180462816154501755156337970787293057763336780781929403669960428385962153893328584704 306048099090262069918923829199597738762475581871430381458221167463961383068919760974066101639 [449162989162876,524602419409499,636473808688545,819569386986102,1173671451987823,2148250013473249,16908749090928287]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n328 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set353 FermatWindowSuccessorSieve.s1212) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:30649354287367∈X
  · exact n329 _c _card _cover (admitChoice h (req 30649354287367 hp) (FermatRank56Midwindow.kill30649354287367 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n330 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n320 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set353 FermatRank56Midwindow.set796) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:22557363029791∈X
  · exact n321 _c _card _cover (admitChoice h (req 22557363029791 hp) (FermatRank56Midwindow.kill22557363029791 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n328 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n331 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set316 FermatRank56Midwindow.set794) : False:=by
  exact lower_fail h _c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n319 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set316 FermatRank56Midwindow.set796) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:7674622441183∈X
  · exact n320 _c _card _cover (admitChoice h (req 7674622441183 hp) (FermatRank56Midwindow.kill7674622441183 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n331 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n307 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set316 FermatRank56Midwindow.set798) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:5639340757447∈X
  · exact n308 _c _card _cover (admitChoice h (req 5639340757447 hp) (FermatRank56Midwindow.kill5639340757447 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n319 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n137 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set316 FermatRank56Midwindow.set804) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:4764716586241∈X
  · exact n138 _c _card _cover (admitChoice h (req 4764716586241 hp) (FermatRank56Midwindow.kill4764716586241 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n307 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n101 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set316 FermatRank56Midwindow.set806) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:4398180729727∈X
  · exact n102 _c _card _cover (admitChoice h (req 4398180729727 hp) (FermatRank56Midwindow.kill4398180729727 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n137 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n53 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set316 FermatRank56Midwindow.set807) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:4398113619967∈X
  · exact n54 _c _card _cover (admitChoice h (req 4398113619967 hp) (FermatRank56Midwindow.kill4398113619967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n101 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n51 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set316 FermatRank56Midwindow.set808) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:2199006445567∈X
  · exact n52 _c _card _cover (admitChoice h (req 2199006445567 hp) (FermatRank56Midwindow.kill2199006445567 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n53 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n49 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set316 FermatRank56Midwindow.set809) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1409835189361∈X
  · exact n50 _c _card _cover (admitChoice h (req 1409835189361 hp) (FermatRank56Midwindow.kill1409835189361 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n51 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n333 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s184 FermatWindowSuccessorSieve.s785) : False:=by
  exact lower_fail h _c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n334 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set266 FermatWindowSuccessorSieve.s1215) : False:=by
  exact lower_fail h _c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n332 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set266 FermatRank56Midwindow.set810) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1409835189361∈X
  · exact n333 _c _card _cover (admitChoice h (req 1409835189361 hp) (FermatRank56Midwindow.kill1409835189361 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n334 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n48 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set266 FermatRank56Midwindow.set811) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:404616347647∈X
  · exact n49 _c _card _cover (admitChoice h (req 404616347647 hp) (FermatRank56Midwindow.kill404616347647 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n332 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n46 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set266 FermatRank56Midwindow.set812) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:88114671487∈X
  · exact n47 _c _card _cover (admitChoice h (req 88114671487 hp) (FermatRank56Midwindow.kill88114671487 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n48 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n335 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set239 FermatRank56Midwindow.set784) : False:=by
  exact lower_fail h _c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n45 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set239 FermatRank56Midwindow.set812) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:34360786951∈X
  · exact n46 _c _card _cover (admitChoice h (req 34360786951 hp) (FermatRank56Midwindow.kill34360786951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n335 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n336 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set222 FermatRank56Midwindow.set935) : False:=by
  exact FermatRank64NineGate.excluded _cover h (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n44 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set222 FermatRank56Midwindow.set937) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:34360131583∈X
  · exact n45 _c _card _cover (admitChoice h (req 34360131583 hp) (FermatRank56Midwindow.kill34360131583 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n336 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n337 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set184 FermatRank56Midwindow.set964) : False:=by
  exact FermatRank64NineGate.excluded _cover h (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n43 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set184 FermatRank56Midwindow.set966) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:33273350167∈X
  · exact n44 _c _card _cover (admitChoice h (req 33273350167 hp) (FermatRank56Midwindow.kill33273350167 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n337 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n338 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set94 FermatRank56Midwindow.set965) : False:=by
  exact FermatRank64NineGate.excluded _cover h (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n42 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set94 FermatRank56Midwindow.set966) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:17180131327∈X
  · exact n43 _c _card _cover (admitChoice h (req 17180131327 hp) (FermatRank56Midwindow.kill17180131327 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n338 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n40 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set94 FermatRank56Midwindow.set985) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:7482723967∈X
  · exact n41 _c _card _cover (admitChoice h (req 7482723967 hp) (FermatRank56Midwindow.kill7482723967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n42 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n38 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set94 FermatRank56Midwindow.set986) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:5091590143∈X
  · exact n39 _c _card _cover (admitChoice h (req 5091590143 hp) (FermatRank56Midwindow.kill5091590143 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n40 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n36 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set94 FermatRank56Midwindow.set987) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:4295032831∈X
  · exact n37 _c _card _cover (admitChoice h (req 4295032831 hp) (FermatRank56Midwindow.kill4295032831 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n38 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n339 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set43 FermatRank56Midwindow.set991) : False:=by
  exact FermatRank64NineGate.excluded _cover h (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n35 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set43 FermatRank56Midwindow.set992) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:3161065447∈X
  · exact n36 _c _card _cover (admitChoice h (req 3161065447 hp) (FermatRank56Midwindow.kill3161065447 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n339 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n33 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set43 FermatRank56Midwindow.set993) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:2147483647∈X
  · exact n34 _c _card _cover (admitChoice h (req 2147483647 hp) (FermatRank56Midwindow.kill2147483647 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n35 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n31 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set43 FermatRank56Midwindow.set994) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:2079620083∈X
  · exact n32 _c _card _cover (admitChoice h (req 2079620083 hp) (FermatRank56Midwindow.kill2079620083 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n33 _c _card _cover (exclude h req hp (by decide +kernel))

end FermatRank70Nonminimal
#print axioms FermatRank70Nonminimal.n31
