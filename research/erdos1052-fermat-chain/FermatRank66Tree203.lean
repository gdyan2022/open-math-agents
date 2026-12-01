import BinaryChildSieveClash00
import BinaryChildSieveClash01
import BinaryChildSieveSets04
import BinaryChildSieveSets05
import BinaryChildSieveSets06
import BinaryChildSieveSets07
import BinaryChildSieveSets13
import BinaryChildSieveSets15
import BinaryChildSieveSets27
import BinaryChildSieveSets28
import BinaryRank56Clash05
import BinaryRank56Clash06
import BinaryRank56Clash08
import BinaryRank56Clash10
import BinaryRank56Clash11
import BinaryRank56Sets04
import BinaryRank56Sets14
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank60Clash01
import FermatRank62Clash00
import FermatRank62Sets00
import FermatRank62Sets08
import FermatRank62Sets22
import FermatRank64NineGate
import FermatRank64Sets00
import FermatRank64Sets06
import FermatRank64Sets09
import FermatRank66Sets00
import FermatRank66Sets01
import FermatRank66Sets02
import FermatRank66Sets04
import FermatRank66Tree201
import FermatRank66Tree202

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank66Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6537 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab125 FermatRank64Midwindow.lab795) : False:=by
  exact _c.finish lab125 FermatRank64Midwindow.lab795 h 1219767446077951 34 757749953792236366383880329947044006708341826877404400323889043108124655530253020673183433321122667042234418016269893632 378874976896119302631161353033736670032869908213427806787148959860019339714550560697664316377652762854148280493644966017 [11507323462185524,15458037446650514,24334908942730632,62606665930681005]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6538 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab72 lab228) : False:=by
  exact _c.finish lab72 lab228 h 1219767446077951 35 90330833648709817693696061366444111670057991370845365562902574909701902333528163513324669995441754703788091899904 45165416824355088345117042511978460190586020947421771642206884673797185844991471150132231250975650969091516577351 [8806712162490300,10778550603991964,14135277113153778,21125512148741791,44608952610824227]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6536 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab72 FermatRank64Midwindow.lab795) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:980775587545087∈X
  · exact n6537 _c _card _cover (admitChoice h (req 980775587545087 hp) (FermatRank62Midwindow.kill980775587545087 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6538 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6539 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab21 lab399) : False:=by
  exact _c.finish FermatRank62Midwindow.lab21 lab399 h 980775587545087 36 176427409470136362683000119856336155605582014396182354615044091620511527995172194361962246084847177155836116992 88213704735068641853817550446254141746616230516929640892001445735403556144611834822871671998569175441190705629 [6896000931675097,8331715208232467,10687742194287228,15266375886425676,28020721583175852,253245722291687697]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6535 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab21 FermatRank64Midwindow.lab795) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:802455168387583∈X
  · exact n6536 _c _card _cover (admitChoice h (req 802455168387583 hp) (FermatRank62Midwindow.kill802455168387583 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6539 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6523 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab21 FermatRank64Midwindow.lab798) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:609883723038847∈X
  · exact n6524 _c _card _cover (admitChoice h (req 609883723038847 hp) (FermatRank60Midwindow.kill609883723038847 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6535 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6515 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab21 FermatRank62Midwindow.lab1773) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:245193896886271∈X
  · exact n6516 _c _card _cover (admitChoice h (req 245193896886271 hp) (FermatRank60Midwindow.kill245193896886271 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6523 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6541 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab51 FermatRank64Midwindow.lab532) : False:=by
  exact _c.finish FermatRank64Midwindow.lab51 FermatRank64Midwindow.lab532 h 609883723038847 36 5257866306382045003055291043142141903308854110922740762584616193086524835063715032931130687771291680768 2628933153191062862617871499088388471797133398841646451677818647075040056723703387405234554917979946437 [2344872078157202,2552323905813412,2816123009000116,3162834376980430,3638835304449911,4333018578910209]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6542 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1 FermatRank64Midwindow.lab796) : False:=by
  exact _c.finish FermatRank62Midwindow.lab1 FermatRank64Midwindow.lab796 h 609883723038847 37 2507146027747175694968839189120360328344752364598627454082782837432157914668900982347073882947584 1253573013873612205730355732428102525881195957948937299430620021277603217870131520068015112300067 [1904168372177861,2023449759732861,2166949036518000,2342875022020932,2563619009224720,2848807360134238,3231484602455757]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6540 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1 FermatRank62Midwindow.lab1772) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:245193896886271∈X
  · exact n6541 _c _card _cover (admitChoice h (req 245193896886271 hp) (FermatRank60Midwindow.kill245193896886271 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6542 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6514 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1 FermatRank62Midwindow.lab1773) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:70369817919487∈X
  · exact n6515 _c _card _cover (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6540 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6486 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab1 FermatWindowSuccessorSieve.s1106) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:70368206127103∈X
  · exact n6487 _c _card _cover (admitChoice h (req 70368206127103 hp) (FermatRank56Midwindow.kill70368206127103 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6514 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6543 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s294 FermatRank62Midwindow.lab1774) : False:=by
  exact _c.finish FermatWindowSuccessorSieve.s294 FermatRank62Midwindow.lab1774 h 70368206127103 38 1253573013873587847484419594560180164172376182299313727041391418716078957334450491173536941473792 626786506936866211533082817890261849160284619590925716906301853412711769765157853378443668407603 [329486998785714,365902480674390,414226966669022,481444361074102,581326271084368,745325022004258,1064359762535243,1955335232320991]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6485 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s294 FermatWindowSuccessorSieve.s1106) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:10427556104353∈X
  · exact n6486 _c _card _cover (admitChoice h (req 10427556104353 hp) (FermatWindowSuccessorSieve.kill10427556104353 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6543 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6544 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s252 FermatWindowSuccessorSieve.s1107) : False:=by
  exact lower_fail h _c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6484 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s252 FermatWindowSuccessorSieve.s1109) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:5213778052177∈X
  · exact n6485 _c _card _cover (admitChoice h (req 5213778052177 hp) (FermatWindowSuccessorSieve.kill5213778052177 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6544 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6545 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s207 FermatWindowSuccessorSieve.s1105) : False:=by
  exact lower_fail h _c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6483 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s207 FermatWindowSuccessorSieve.s1109) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:4764716586241∈X
  · exact n6484 _c _card _cover (admitChoice h (req 4764716586241 hp) (FermatRank56Midwindow.kill4764716586241 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6545 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6546 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s186 FermatWindowSuccessorSieve.s1108) : False:=by
  exact lower_fail h _c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6482 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s186 FermatWindowSuccessorSieve.s1109) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:4398113619967∈X
  · exact n6483 _c _card _cover (admitChoice h (req 4398113619967 hp) (FermatRank56Midwindow.kill4398113619967 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6546 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6547 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set186 FermatWindowSuccessorSieve.s1151) : False:=by
  exact lower_fail h _c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6481 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set186 FermatRank56Midwindow.set579) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1567295250757∈X
  · exact n6482 _c _card _cover (admitChoice h (req 1567295250757 hp) (FermatWindowSuccessorSieve.kill1567295250757 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6547 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6479 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set186 FermatRank56Midwindow.set580) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:239447164927∈X
  · exact n6480 _c _card _cover (admitChoice h (req 239447164927 hp) (FermatRank56Midwindow.kill239447164927 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6481 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6477 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set186 FermatRank56Midwindow.set581) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:39444906847∈X
  · exact n6478 _c _card _cover (admitChoice h (req 39444906847 hp) (FermatRank56Midwindow.kill39444906847 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6479 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6475 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set186 FermatRank56Midwindow.set583) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:34360786951∈X
  · exact n6476 _c _card _cover (admitChoice h (req 34360786951 hp) (FermatRank56Midwindow.kill34360786951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6477 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6553 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s204 FermatWindowSuccessorSieve.s630) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6555 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s219 FermatWindowSuccessorSieve.s629) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6557 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatWindowSuccessorSieve.s237 FermatWindowSuccessorSieve.s628) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6560 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab0 FermatWindowSuccessorSieve.s549) : False:=by
  exact upper_fail h _c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6563 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab28 FermatRank62Midwindow.lab719) : False:=by
  exact _c.finish FermatRank62Midwindow.lab28 FermatRank62Midwindow.lab719 h 1219767446077951 36 18513945822041765917651991185210086268071300205812057224785274555227811729329364720893268420722688 9256972911020947498182571704019776307046830913109810343291065799787708478216225241479596146045039 [5163531873822609,5689073908927777,6376217150120191,7313040696600702,8665843443355893,10790753207831761]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6564 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab10 FermatRank62Midwindow.lab710) : False:=by
  exact _c.finish FermatRank62Midwindow.lab10 FermatRank62Midwindow.lab710 h 1219767446077951 37 263094979771356932158094831325592135647663238678217412715859445420294925290387275776 131547489885681252598215138121571832438573933191595201032720735763948587685405380497 [1746715824584987,1767931356847993,1790926875570433,1815936201252018,1843235982860218,1873155974430595,1906092419845542]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n6562 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab10 FermatRank62Midwindow.lab719) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:70369817919487∈X
  · exact n6563 _c _card _cover (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n6564 _c _card _cover (exclude h req hp (by decide +kernel))

end FermatRank66Midwindow
#print axioms FermatRank66Midwindow.n6562
