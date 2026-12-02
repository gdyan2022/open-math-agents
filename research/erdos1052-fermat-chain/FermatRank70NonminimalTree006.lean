import BinaryChildSieveSets11
import BinaryChildSieveSets30
import BinaryRank56Clash11
import BinaryRank56Clash12
import FermatMiddleSixteen
import FermatRank58Clash00
import FermatRank60Clash01
import FermatRank60Sets01
import FermatRank60Sets02
import FermatRank60Sets04
import FermatRank60Sets06
import FermatRank60Sets07
import FermatRank60Sets08
import FermatRank60Sets09
import FermatRank60Sets11
import FermatRank60Sets17
import FermatRank62Sets05
import FermatRank62Sets06
import FermatRank62Sets07
import FermatRank62Sets23
import FermatRank64NineGate
import FermatRank70NonminimalExtra003
import FermatRank70NonminimalExtra004
import FermatRank70NonminimalTree003
import FermatRank70NonminimalTree004
import FermatRank70NonminimalTree005
import FermatVariableOrdinaryContext

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank70Nonminimal
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n240 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab467 FermatRank62Midwindow.lab1877) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828648012613111∈X
  · exact n241 _c _card _cover (admitChoice h (req 828648012613111 hp) (FermatRank60Midwindow.kill828648012613111 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n242 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n232 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab467 FermatRank60Midwindow.lab1366) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:609883723038847∈X
  · exact n233 _c _card _cover (admitChoice h (req 609883723038847 hp) (FermatRank60Midwindow.kill609883723038847 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n240 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n245 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab580 FermatRank62Midwindow.lab1878) : False:=by
  exact _c.finish FermatRank62Midwindow.lab580 FermatRank62Midwindow.lab1878 h 980794302729343 42 191133444200603417395022741692016491048444395474003672568576906342994846599242678789290722822012286929624629248 95566722100302048218634857073765330412495757774693273951416959283919013056077681734333743714598375792184671913 [11821951715400414,16185502659619782,26427946350884631,78952557495023927]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n246 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab498 FermatRank62Midwindow.lab1873) : False:=by
  exact _c.finish FermatRank62Midwindow.lab498 FermatRank62Midwindow.lab1873 h 980794302729343 43 15479009260885841865007034524704783371346053929927883561899121595861295950217549233367610882067533922304 7739504630442957768659391231171563672100997599677558155216981191375509181231721750006196202007255484833 [9034566479946611,11230198452481920,15071676919085915,23519000565258626,57254365732813419]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n244 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab498 FermatRank62Midwindow.lab1878) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828648012613111∈X
  · exact n245 _c _card _cover (admitChoice h (req 828648012613111 hp) (FermatRank60Midwindow.kill828648012613111 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n246 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n247 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s465 FermatRank62Midwindow.lab1876) : False:=by
  exact _c.finish FermatWindowSuccessorSieve.s465 FermatRank62Midwindow.lab1876 h 828648012613111 44 120929759850670639570367457224256120088641046327561590327336887467666374611074603385684460016152608768 60464879925335706709303650341126916781029222908304355244032812035941609427033911090059255842953752799 [6875908168384424,8281382615771567,10537977104607516,14754572122685831,25445055483880957,106782132843521381]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n243 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s465 FermatRank62Midwindow.lab1878) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:609883723038847∈X
  · exact n244 _c _card _cover (admitChoice h (req 609883723038847 hp) (FermatRank60Midwindow.kill609883723038847 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n247 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n231 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s465 FermatRank60Midwindow.lab1366) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:562956395855863∈X
  · exact n232 _c _card _cover (admitChoice h (req 562956395855863 hp) (FermatRank60Midwindow.kill562956395855863 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n243 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n203 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s465 FermatRank60Midwindow.lab1367) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:360917808476671∈X
  · exact n204 _c _card _cover (admitChoice h (req 360917808476671 hp) (FermatRank58Midwindow.kill360917808476671 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n231 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n181 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s465 FermatRank60Midwindow.lab1368) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:237438626791711∈X
  · exact n182 _c _card _cover (admitChoice h (req 237438626791711 hp) (FermatRank56Midwindow.kill237438626791711 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n203 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n171 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s465 FermatRank60Midwindow.lab1369) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:180458891050561∈X
  · exact n172 _c _card _cover (admitChoice h (req 180458891050561 hp) (FermatRank56Midwindow.kill180458891050561 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n181 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n169 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s465 FermatRank60Midwindow.lab1370) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:103581759832063∈X
  · exact n170 _c _card _cover (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n171 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n167 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s465 FermatWindowSuccessorSieve.s1214) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:70369817919487∈X
  · exact n168 _c _card _cover (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n169 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n250 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab121 FermatRank60Midwindow.lab908) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n253 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab491 FermatRank60Midwindow.lab764) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n255 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab515 FermatRank60Midwindow.lab754) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n257 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab616 FermatRank60Midwindow.lab616) : False:=by
  exact _c.completeState row257 (by simpa only [same257] using h) (close257)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n258 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab230 FermatRank60Midwindow.lab230) : False:=by
  exact _c.completeState row258 (by simpa only [same258] using h) (close258)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n256 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab230 FermatRank60Midwindow.lab616) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n257 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n258 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n254 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab230 FermatRank60Midwindow.lab754) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828648012613111∈X
  · exact n255 _c _card _cover (admitChoice h (req 828648012613111 hp) (FermatRank60Midwindow.kill828648012613111 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n256 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n252 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab230 FermatRank60Midwindow.lab764) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:609883723038847∈X
  · exact n253 _c _card _cover (admitChoice h (req 609883723038847 hp) (FermatRank60Midwindow.kill609883723038847 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n254 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n262 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab520 FermatRank60Midwindow.lab768) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n264 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab745 FermatRank60Midwindow.lab745) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n265 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab493 FermatRank60Midwindow.lab493) : False:=by
  exact _c.completeState row265 (by simpa only [same265] using h) (close265)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n263 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab493 FermatRank60Midwindow.lab745) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n264 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n265 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n261 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab493 FermatRank60Midwindow.lab768) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:828648012613111∈X
  · exact n262 _c _card _cover (admitChoice h (req 828648012613111 hp) (FermatRank60Midwindow.kill828648012613111 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n263 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n268 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab757 FermatRank60Midwindow.lab757) : False:=by
  exact _c.completeState row268 (by simpa only [same268] using h) (close268)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n269 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab517 FermatRank60Midwindow.lab517) : False:=by
  exact _c.completeState row269 (by simpa only [same269] using h) (close269)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n267 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab517 FermatRank60Midwindow.lab757) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n268 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n269 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n271 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab652 FermatRank60Midwindow.lab652) : False:=by
  exact _c.finish FermatRank60Midwindow.lab652 FermatRank60Midwindow.lab652 h 3000000000000001 42 162187239580481689915493659238632162963110952841927661645005731524367056108347185100106428058414293391264409684172805708984614912 81093619790240955874829776118773321083291972074719831683653605785757725903917626558156803764053115422313641113502589152235209273 [30707010504711540,39635258711935578,57053269427146055,106045738392246311]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n272 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab359 FermatRank60Midwindow.lab359) : False:=by
  exact _c.finish FermatRank60Midwindow.lab359 FermatRank60Midwindow.lab359 h 3000000000000001 43 132965705964673488428330650389129119374757899325365774581259663052369002848506022999780637327761076475138834169856 66482852982336889651671875520389848734003729901195860357569738973854207272528502328185543721314172622781638036423 [19656295999899220,22650534099201706,26957233594956476,33681537428360683,45653499398782874]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n270 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab359 FermatRank60Midwindow.lab652) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n271 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n272 _c _card _cover (exclude h req hp (by decide +kernel))

end FermatRank70Nonminimal
#print axioms FermatRank70Nonminimal.n270
