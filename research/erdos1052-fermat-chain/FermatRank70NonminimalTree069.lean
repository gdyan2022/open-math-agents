import BinaryRank56Clash12
import FermatMiddleSixteen
import FermatRank58Sets00
import FermatRank60Clash00
import FermatRank60Clash01
import FermatRank60Clash02
import FermatRank60Clash03
import FermatRank60Sets02
import FermatRank60Sets03
import FermatRank60Sets04
import FermatRank60Sets05
import FermatRank60Sets06
import FermatRank60Sets07
import FermatRank60Sets08
import FermatRank60Sets13
import FermatRank60Sets16
import FermatRank62Sets06
import FermatRank62Sets07
import FermatRank62Sets08
import FermatRank62Sets09
import FermatRank62Sets17
import FermatRank62Sets19
import FermatRank62Sets20
import FermatRank62Sets22
import FermatRank64NineGate
import FermatRank70NonminimalExtra026
import FermatRank70NonminimalExtra027
import FermatRank70NonminimalTree068
import FermatVariableOrdinaryContext

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank70Nonminimal
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2262 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1553 FermatRank62Midwindow.lab1553) : False:=by
  exact _c.completeState row2262 (by simpa only [same2262] using h) (close2262)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2263 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab506 FermatRank60Midwindow.lab506) : False:=by
  exact _c.completeState row2263 (by simpa only [same2263] using h) (close2263)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2261 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab506 FermatRank62Midwindow.lab1553) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1443671237959933∈X
  · exact n2262 _c _card _cover (admitChoice h (req 1443671237959933 hp) (FermatRank60Midwindow.kill1443671237959933 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2263 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2257 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab506 FermatRank60Midwindow.lab1066) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n2258 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2261 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2266 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1370 FermatRank62Midwindow.lab1370) : False:=by
  exact _c.completeState row2266 (by simpa only [same2266] using h) (close2266)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2267 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab639 FermatRank62Midwindow.lab639) : False:=by
  exact _c.finish FermatRank62Midwindow.lab639 FermatRank62Midwindow.lab639 h 3000000000000001 42 117047589777069765568392209295231921536283046229477975629113748021141585503399329069821255603948916647657472 58523794888534953631827688378639372012539174641225239778817943092344796095877093410936702642444075867562697 [34694164510121840,46737234393064073,73541368222523616,185204336693503799]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2265 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab639 FermatRank62Midwindow.lab1370) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n2266 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2267 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2270 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1399 FermatRank62Midwindow.lab1399) : False:=by
  exact _c.completeState row2270 (by simpa only [same2270] using h) (close2270)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2271 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab668 FermatRank62Midwindow.lab668) : False:=by
  exact _c.finish FermatRank62Midwindow.lab668 FermatRank62Midwindow.lab668 h 3000000000000001 42 1828868590266715087006128270237998774004422597335593369204902312830337273490614516715957118811701822619648 914434295133358650532889691793172867840895488791838669999924325510133721957330730914097388520348944748377 [34693049373162406,46735161382606881,73536107432787505,185170120157074238]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2269 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab668 FermatRank62Midwindow.lab1399) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n2270 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2271 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2273 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab752 FermatRank62Midwindow.lab1814) : False:=by
  exact _c.finish FermatRank62Midwindow.lab752 FermatRank62Midwindow.lab1814 h 2887375299825517 42 17428081012201683475278155007803931934688267380374342805914866555600109941359381446627247695824299815749397272311365632 8714040506100854027664810764347112556213843359965567514879327744994265810647057949652772786745533323146904105343080497 [29779408863706401,38532559660868366,55733601087593768,105018087889643478]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2274 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab217 FermatRank62Midwindow.lab1811) : False:=by
  exact _c.finish FermatRank60Midwindow.lab217 FermatRank62Midwindow.lab1811 h 2887375299825517 43 14288035861458711617235377111234365421909551541684323196913299318987009949145425911843414990716420489216 7144017930729371741198711666345727169956401329750110477062180001151458683360615441302841142130739856847 [19280791390658541,22294607626353537,26666175723222573,33579780850669355,46161619878702622]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2272 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab217 FermatRank62Midwindow.lab1814) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n2273 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2274 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2268 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab217 FermatRank62Midwindow.lab1818) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980794302729343∈X
  · exact n2269 _c _card _cover (admitChoice h (req 980794302729343 hp) (FermatRank60Midwindow.kill980794302729343 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2272 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2264 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab217 FermatRank60Midwindow.lab1314) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980756872896511∈X
  · exact n2265 _c _card _cover (admitChoice h (req 980756872896511 hp) (FermatRank60Midwindow.kill980756872896511 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2268 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2256 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab217 FermatRank60Midwindow.lab1319) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n2257 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2264 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2254 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab217 FermatRank60Midwindow.lab1320) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:245191092879871∈X
  · exact n2255 _c _card _cover (admitChoice h (req 245191092879871 hp) (FermatRank60Midwindow.kill245191092879871 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2256 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2252 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab217 FermatRank60Midwindow.lab1321) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:180458904744991∈X
  · exact n2253 _c _card _cover (admitChoice h (req 180458904744991 hp) (FermatRank60Midwindow.kill180458904744991 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2254 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2277 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab457 FermatRank60Midwindow.lab706) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2279 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab618 FermatRank60Midwindow.lab618) : False:=by
  exact _c.finish FermatRank60Midwindow.lab618 FermatRank60Midwindow.lab618 h 3000000000000001 42 272313765815651304301221171996936436479504177818349106342419789931251717833740335103550745247254684621084332379865088 136156882907825905766841798184629197431519904829142721872772870951980943111616120679780211918442295089369224796132601 [22548198334136873,26808894097916961,33444540028730114,45208138049988481]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2280 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab257 FermatRank60Midwindow.lab257) : False:=by
  exact _c.finish FermatRank60Midwindow.lab257 FermatRank60Midwindow.lab257 h 3000000000000001 43 223250560335292369019302767363036959717336742838817549951770301859172030455397279872553359229944070144 111625280167646483945017161176665117114986262951071107442454179954999551061919347759796285661175462151 [16029793390455774,17878642766213980,20338933181252621,23774075775575437,28906626651410152]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2278 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab257 FermatRank60Midwindow.lab618) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n2279 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2280 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2276 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab257 FermatRank60Midwindow.lab706) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n2277 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2278 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2284 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab714 FermatRank60Midwindow.lab714) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2285 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab467 FermatRank60Midwindow.lab467) : False:=by
  exact _c.completeState row2285 (by simpa only [same2285] using h) (close2285)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2283 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab467 FermatRank60Midwindow.lab714) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n2284 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2285 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2286 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab382 FermatRank60Midwindow.lab654) : False:=by
  exact _c.finish FermatRank60Midwindow.lab382 FermatRank60Midwindow.lab654 h 1219767446077951 43 3572008965364677904308844277808591355477387885421080799228324829746752487286356477960853747679105122304 1786004482682346356002446717545246445096304015953671340601672367956778182591013918733688046617714345831 [10372740296720439,12629099446127027,16361880744623531,23724848767370351,45025928544541440]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2282 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab382 FermatRank60Midwindow.lab714) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n2283 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2286 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2289 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab551 FermatRank62Midwindow.lab1618) : False:=by
  exact _c.finish FermatRank62Midwindow.lab551 FermatRank62Midwindow.lab1618 h 1219767446077951 42 479426927726877759768134489273269950612615357355941788176849911894595934221923651869987862953774762588805005312 239713463863439667547840431928325049456994241589217780493816349743232132522872132258155882691798738489941655143 [12782059839472257,16625933348217792,24298405374885855,47194347052119324]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2290 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab440 FermatRank62Midwindow.lab1823) : False:=by
  exact _c.finish FermatRank60Midwindow.lab440 FermatRank62Midwindow.lab1823 h 980756872896511 43 3745522872866232498188550697447421489161057479343295220131639936676530736108778530234280179326365332725039104 1872761436433124997160597052111383640541678262608255923758652872352169882336675628915791592562402319864587449 [9205319073409144,11501833746369546,15577679512277558,24808505271989534,65797290724526627]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2288 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab440 FermatRank60Midwindow.lab1324) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:721835618979967∈X
  · exact n2289 _c _card _cover (admitChoice h (req 721835618979967 hp) (FermatRank60Midwindow.kill721835618979967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2290 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2291 {X:Finset ℕ} (_c:FermatVariableOrdinaryContext.Context 68 3536 131426680645664 65713340344016 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab14 FermatRank60Midwindow.lab1318) : False:=by
  exact _c.finish FermatRank58Midwindow.lab14 FermatRank60Midwindow.lab1318 h 721835618979967 44 6976580010477886531853211480094904991166773213713048435992821933099125951731164996017292475935752192 3488290005238971953389159864727353528761923696257799746544798357069053379800538702356308293972550841 [5350238277119659,6287858917087991,7701873156118132,10079004883443953,14911435712051818,30065960533198429]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatRank70Nonminimal
#print axioms FermatRank70Nonminimal.n2291
