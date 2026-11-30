import BinaryChildSieveClash00
import BinaryChildSieveSets05
import BinaryChildSieveSets06
import BinaryChildSieveSets08
import BinaryChildSieveSets19
import BinaryChildSieveSets21
import BinaryNineWindowSets02
import BinaryNineWindowSets05
import BinaryRank56Clash05
import BinaryRank56Clash06
import BinaryRank56Clash07
import BinaryRank56Clash08
import BinaryRank56Clash10
import BinaryRank56Clash11
import BinaryRank56Clash12
import BinaryRank56Sets03
import BinaryRank56Sets05
import BinaryRank56Sets06
import BinaryRank56Sets07
import BinaryRank56Sets08
import BinaryRank56Sets11
import BinaryRank56Sets16
import BinaryRank56Sets18
import BinaryRank56Sets21
import BinaryRank56Sets23
import FermatRank60Context
import FermatRank60Sets03
import FermatRank60Sets05
import FermatRank60Sets09
import FermatRank60Sets11
import FermatRank60Tree010
import FermatRank60Tree020

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank60Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n711 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab282 lab744) : False:=by
  exact c.finish lab282 lab744 h 734152435348015 32 3869693268388141555400388385992083414805892054685726296262496120154896819328994715038755766846124720128 1934846634194073413183700117599245144847091683862970434420955234212439515955688473833889906195817535697 [23492877931136495,31843938210849552265114451624399]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n713 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab404 lab746) : False:=by
  exact c.finish lab404 lab746 h 609883723038847 32 16230669954373455678382070608920139435054012268536560547318972526750164348898879849265913467905768298131750912 8115334977186749235339823104605606087919116932030428915697612841469649380411463295273961617063323173853434577 [12137264600536374,31097909164301148]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n714 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s345 lab881) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s345 lab881 h 609883723038847 33 30231978659282355901565534265563151678171031677232236689550750938710131401007771211240279428485349376 15115989329641271507100009094814028430163896278028701329869951718658955027266109890808858122594128593 [5331843563145589,7033628597877006,10653231302818360]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n712 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s345 lab882) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n713 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n714 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n710 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s345 lab883) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163124531071∈X
  · exact n711 c (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n712 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n708 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s345 lab884) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n709 c (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n710 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n706 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s345 lab885) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369817919487∈X
  · exact n707 c (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n708 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n704 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s345 FermatRank56Midwindow.set453) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70368206127103∈X
  · exact n705 c (admitChoice h (req 70368206127103 hp) (FermatRank56Midwindow.kill70368206127103 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n706 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n715 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s250 FermatWindowSuccessorSieve.s849) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s250 FermatWindowSuccessorSieve.s849 h 70368206127103 34 3778997332410294487695691783195393959771378959654029586193843867338766425125971401405034928560668672 1889498666205346056440371677085536208195674732897172319278072818632484305287077788206801601747772073 [323133227301231,362602318946665,416678432852281,495311572836959]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n703 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s250 FermatRank56Midwindow.set453) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:10097896152823∈X
  · exact n704 c (admitChoice h (req 10097896152823 hp) (FermatWindowSuccessorSieve.kill10097896152823 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n715 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n716 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s205 FermatWindowSuccessorSieve.s790) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n702 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatWindowSuccessorSieve.s205 FermatRank56Midwindow.set453) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4764716586241∈X
  · exact n703 c (admitChoice h (req 4764716586241 hp) (FermatRank56Midwindow.kill4764716586241 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n716 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n717 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set320 FermatWindowSuccessorSieve.s853) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n701 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set320 FermatRank56Midwindow.set453) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4398113619967∈X
  · exact n702 c (admitChoice h (req 4398113619967 hp) (FermatRank56Midwindow.kill4398113619967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n717 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n718 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set317 FermatRank56Midwindow.set449) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n700 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set317 FermatRank56Midwindow.set453) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1262237019103∈X
  · exact n701 c (admitChoice h (req 1262237019103 hp) (FermatRank56Midwindow.kill1262237019103 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n718 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n719 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set271 FermatRank56Midwindow.set464) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n699 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set271 FermatRank56Midwindow.set466) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:404616347647∈X
  · exact n700 c (admitChoice h (req 404616347647 hp) (FermatRank56Midwindow.kill404616347647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n719 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n720 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set204 FermatRank56Midwindow.set740) : False:=by
  exact c.finish FermatRank56Midwindow.set204 FermatRank56Midwindow.set740 h 404616347647 39 5374315720233384717950274083194702374071358981561107238216968175616 2687157860195044515268207236985813071143162567393294037260859492571 [1337540171269,1423939570026,1527975450109,1655661748688,1816097341577,2023735113053,2302999228126,2698676636162,3302725696665,4338576938659]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n698 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set204 FermatRank56Midwindow.set747) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:39444906847∈X
  · exact n699 c (admitChoice h (req 39444906847 hp) (FermatRank56Midwindow.kill39444906847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n720 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n380 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set204 FermatRank56Midwindow.set750) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact n381 c (admitChoice h (req 34360786951 hp) (FermatRank56Midwindow.kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n698 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n378 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set204 FermatRank56Midwindow.set753) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:33273350167∈X
  · exact n379 c (admitChoice h (req 33273350167 hp) (FermatRank56Midwindow.kill33273350167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n380 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n722 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set219 FermatRank56Midwindow.set676) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n723 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set159 FermatRank56Midwindow.set748) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n721 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set159 FermatRank56Midwindow.set751) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:33273350167∈X
  · exact n722 c (admitChoice h (req 33273350167 hp) (FermatRank56Midwindow.kill33273350167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n723 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n377 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set159 FermatRank56Midwindow.set753) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:25288523647∈X
  · exact n378 c (admitChoice h (req 25288523647 hp) (FermatRank56Midwindow.kill25288523647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n721 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n367 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set159 FermatRank56Midwindow.set754) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact n368 c (admitChoice h (req 17180131327 hp) (FermatRank56Midwindow.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n377 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n728 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set240 FermatRank56Midwindow.set852) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n729 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set227 FermatRank56Midwindow.set957) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n727 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set227 FermatRank56Midwindow.set958) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360131583∈X
  · exact n728 c (admitChoice h (req 34360131583 hp) (FermatRank56Midwindow.kill34360131583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n729 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n735 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatNineWindowBoxes.extra101 FermatNineWindowBoxes.extra222) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n736 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set292 FermatNineWindowBoxes.extra224) : False:=by
  exact c.finish FermatRank56Midwindow.set292 FermatNineWindowBoxes.extra224 h 1262237019103 35 53227081378768055205178920593985786370596109113411319244330001320641524900292701690805759246336 26613540689499231690905551789207569769414039997644235975583481702994948005856387480612982306727 [8085424204536,9613935530540,12024973732887,16393068865184,26728740081838]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatRank60Midwindow
#print axioms FermatRank60Midwindow.n736
