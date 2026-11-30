import BinaryChildSieveClash00
import BinaryChildSieveSets04
import BinaryChildSieveSets05
import BinaryChildSieveSets06
import BinaryChildSieveSets08
import BinaryChildSieveSets10
import BinaryChildSieveSets11
import BinaryChildSieveSets12
import BinaryChildSieveSets13
import BinaryChildSieveSets14
import BinaryChildSieveSets15
import BinaryChildSieveSets17
import BinaryChildSieveSets18
import BinaryRank56Clash08
import BinaryRank56Clash10
import BinaryRank56Clash11
import FermatMiddleSixteen
import FermatOrdinaryCountContext
import FermatRank60Clash01
import FermatRank64NineGate
import FermatRank64Sets01
import FermatRank64Sets04
import FermatRank64Sets05
import FermatRank64Tree174

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank64Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5613 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s249 FermatWindowSuccessorSieve.s713) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70368206127103∈X
  · exact n5614 c card cover (admitChoice h (req 70368206127103 hp) (FermatRank56Midwindow.kill70368206127103 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5621 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5611 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s249 FermatWindowSuccessorSieve.s717) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:10097896152823∈X
  · exact n5612 c card cover (admitChoice h (req 10097896152823 hp) (FermatWindowSuccessorSieve.kill10097896152823 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5613 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5634 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s203 FermatWindowSuccessorSieve.s591) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5610 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s203 FermatWindowSuccessorSieve.s717) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4764716586241∈X
  · exact n5611 c card cover (admitChoice h (req 4764716586241 hp) (FermatRank56Midwindow.kill4764716586241 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5634 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5596 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s203 FermatWindowSuccessorSieve.s721) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4398180729727∈X
  · exact n5597 c card cover (admitChoice h (req 4398180729727 hp) (FermatRank56Midwindow.kill4398180729727 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5610 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5638 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s346 FermatWindowSuccessorSieve.s718) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5641 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s478 FermatWindowSuccessorSieve.s714) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5643 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s509 FermatWindowSuccessorSieve.s611) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5645 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab143 FermatWindowSuccessorSieve.s598) : False:=by
  exact c.finish lab143 FermatWindowSuccessorSieve.s598 h 1219767446077951 32 99321317443363589487400730367478846135289196616128904368053432436354331098972384431716845339132832459893834107064560037920768 49660658721681938096415987530927979156739547902553640140151073981055991834770842858290970267962924142574174946334684753580899 [11085531740328549,14998908467287699]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5646 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s432 lab323) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s432 lab323 h 1219767446077951 33 775947792526278042870318205995928485431946848563507065375417440909018211710721753372787854211975253592920578961441875296256 387973896263140777522291147030676762406122060681757936149518067186434182902855224757410339777985538171850276809346887277597 [7290719431319547,8633542569761078,10739108873441999,14515072710275997]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5644 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s432 FermatWindowSuccessorSieve.s598) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:609883723038847∈X
  · exact n5645 c card cover (admitChoice h (req 609883723038847 hp) (FermatRank60Midwindow.kill609883723038847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5646 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5642 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s432 FermatWindowSuccessorSieve.s611) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369817919487∈X
  · exact n5643 c card cover (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5644 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5640 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s432 FermatWindowSuccessorSieve.s714) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369549481983∈X
  · exact n5641 c card cover (admitChoice h (req 70369549481983 hp) (FermatRank56Midwindow.kill70369549481983 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5642 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5649 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s523 FermatWindowSuccessorSieve.s712) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5651 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab113 FermatWindowSuccessorSieve.s710) : False:=by
  exact c.finish lab113 FermatWindowSuccessorSieve.s710 h 609883723038847 32 96993474065784755358789775749491060678993356070438383171927180113627276463840219171598481776496906699115072370180234412032 48496737032892511056918292802224864074183458541655716714016747116732075149253694345426472730489087408212599930923604227373 [11635360632248981,27913336340270665]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5653 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab148 lab462) : False:=by
  exact c.finish lab148 lab462 h 1219767446077951 32 1551895585052556085740636411991856970863893697127014130750834881818036423421443506745575708423950507185841157922883750592512 775947792526280282967004607889116719401523728036702359537737012695578523614437516547819654324200743101232588601194162615931 [11084490018475116,14996939991299689]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5654 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s468 lab333) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s468 lab333 h 1219767446077951 33 12124184258223094419848721968686382584874169508804797896490897514203409557980027396449810222062113337389384046272529301504 6062092129111574650430367943591569648791764071851090390212687800419815266012319801996658014162424637563138672490536645893 [7290282482762784,8632910702560973,10738099705396486,14513167733513408]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5652 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s468 lab462) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:609883723038847∈X
  · exact n5653 c card cover (admitChoice h (req 609883723038847 hp) (FermatRank60Midwindow.kill609883723038847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5654 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5650 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s468 FermatWindowSuccessorSieve.s710) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:562956395855863∈X
  · exact n5651 c card cover (admitChoice h (req 562956395855863 hp) (FermatRank60Midwindow.kill562956395855863 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5652 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5648 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s468 FermatWindowSuccessorSieve.s712) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369817919487∈X
  · exact n5649 c card cover (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5650 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5657 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab152 FermatWindowSuccessorSieve.s600) : False:=by
  exact c.finish lab152 FermatWindowSuccessorSieve.s600 h 1219767446077951 32 53323539917092614670219523408637633652067926660147118125622213030554450306935629074443689107380211228049917590525461063313107946831872 26661769958546384306865591187102391849031277219237572828530973950313642825949150453626410787903136374168883149608434998999449598353797 [11084281883390385,14996546709165042,24051679212170515]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5658 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s489 lab341) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s489 lab341 h 1219767446077951 33 416590155602286052111090026629981512906780677032399360356423539301206643022934602144091321151407900219139981175980164557133655834624 208295077801143968929830309406076222122662499773063609391714358990081443595466676261343401380415197488197346426617009694578146276091 [7290195177270307,8632784452917075,10737898074533153,14512787137899233]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5656 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s489 FermatWindowSuccessorSieve.s600) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:609883723038847∈X
  · exact n5657 c card cover (admitChoice h (req 609883723038847 hp) (FermatRank60Midwindow.kill609883723038847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5658 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5659 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s261 FermatWindowSuccessorSieve.s595) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s261 FermatWindowSuccessorSieve.s595 h 609883723038847 34 5920011844835495322191758773772647746520590580471092722895946051857133573232435252172758897491266278022160178844008448 2960005922417803123513192719775030646944540090334031639598360882346807736746671812765356150865592934499828184321887493 [1814565722832493,1930094453371947,2070131924704508,2243402640779160,2463329559289609]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5655 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s261 FermatWindowSuccessorSieve.s600) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369817919487∈X
  · exact n5656 c card cover (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5659 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5647 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s261 FermatWindowSuccessorSieve.s712) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369549481983∈X
  · exact n5648 c card cover (admitChoice h (req 70369549481983 hp) (FermatRank56Midwindow.kill70369549481983 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5655 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5639 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s261 FermatWindowSuccessorSieve.s714) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70368206127103∈X
  · exact n5640 c card cover (admitChoice h (req 70368206127103 hp) (FermatRank56Midwindow.kill70368206127103 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5647 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5637 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s261 FermatWindowSuccessorSieve.s718) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:10097896152823∈X
  · exact n5638 c card cover (admitChoice h (req 10097896152823 hp) (FermatWindowSuccessorSieve.kill10097896152823 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5639 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5660 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s218 FermatWindowSuccessorSieve.s592) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5636 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s218 FermatWindowSuccessorSieve.s718) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4764716586241∈X
  · exact n5637 c card cover (admitChoice h (req 4764716586241 hp) (FermatRank56Midwindow.kill4764716586241 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5660 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5661 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s182 FermatWindowSuccessorSieve.s716) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n5635 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s182 FermatWindowSuccessorSieve.s718) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4398180729727∈X
  · exact n5636 c card cover (admitChoice h (req 4398180729727 hp) (FermatRank56Midwindow.kill4398180729727 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n5661 c card cover (exclude h req hp (by decide +kernel))

end FermatRank64Midwindow
#print axioms FermatRank64Midwindow.n5635
