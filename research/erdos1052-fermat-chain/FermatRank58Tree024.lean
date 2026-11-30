import BinaryChildSieveSets05
import BinaryChildSieveSets06
import BinaryChildSieveSets19
import BinaryChildSieveSets21
import BinaryRank56Clash05
import BinaryRank56Clash06
import BinaryRank56Clash07
import BinaryRank56Clash08
import BinaryRank56Sets03
import BinaryRank56Sets05
import BinaryRank56Sets06
import BinaryRank56Sets07
import BinaryRank56Sets08
import BinaryRank56Sets11
import BinaryRank56Sets16
import BinaryRank56Sets18
import FermatRank58Context
import FermatRank58Tree015
import FermatRank58Tree023

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank58Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n277 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set252 FermatRank56Midwindow.set750) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:39444906847∈X
  · exact n278 c (admitChoice h (req 39444906847 hp) (FermatRank56Midwindow.kill39444906847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n279 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n419 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s250 FermatRank56Midwindow.set453) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s250 FermatRank56Midwindow.set453 h 10097896152823 32 3778997332410294487695691783195393959771378959654029586193843867338766425125971401405034928560668672 1889498666205346056440371677085536208195674732897172319278072818632484305287077788206801601747772073 [304125390401159,5008701529015553]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n420 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s205 FermatWindowSuccessorSieve.s790) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s205 FermatWindowSuccessorSieve.s790 h 10097896152823 33 793121115182811668249233273384684691424852203020248086810958923702605795573743449276416 396560557591530788702573370018322434177464637612425525620439970268980500585906934269353 [104730043624746,148103373910933,264878545417860]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n418 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s205 FermatRank56Midwindow.set453) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4764716586241∈X
  · exact n419 c (admitChoice h (req 4764716586241 hp) (FermatRank56Midwindow.kill4764716586241 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n420 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n421 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set320 FermatWindowSuccessorSieve.s853) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n417 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set320 FermatRank56Midwindow.set453) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4398113619967∈X
  · exact n418 c (admitChoice h (req 4398113619967 hp) (FermatRank56Midwindow.kill4398113619967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n421 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n422 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set317 FermatRank56Midwindow.set449) : False:=by
  exact c.finish FermatRank56Midwindow.set317 FermatRank56Midwindow.set449 h 4398113619967 35 5635378480659441614009426597059968236594249315449419583420595621714722816 2817689240333481605770274784219135128499640994612390776067760744005586391 [26222919533677,30704208327427,37501284526249,49034656898265,72901818856718]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n416 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set317 FermatRank56Midwindow.set453) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1262237019103∈X
  · exact n417 c (admitChoice h (req 1262237019103 hp) (FermatRank56Midwindow.kill1262237019103 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n422 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n423 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set271 FermatRank56Midwindow.set464) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n415 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set271 FermatRank56Midwindow.set466) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:404616347647∈X
  · exact n416 c (admitChoice h (req 404616347647 hp) (FermatRank56Midwindow.kill404616347647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n423 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n424 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set204 FermatRank56Midwindow.set740) : False:=by
  exact c.finish FermatRank56Midwindow.set204 FermatRank56Midwindow.set740 h 404616347647 37 5374315720233384717950274083194702374071358981561107238216968175616 2687157860195044515268207236985813071143162567393294037260859492571 [1268948367615,1348995382130,1445382182535,1563680540428,1712320350630,1904691871109,2163423517330]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n414 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set204 FermatRank56Midwindow.set747) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:39444906847∈X
  · exact n415 c (admitChoice h (req 39444906847 hp) (FermatRank56Midwindow.kill39444906847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n424 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n276 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set204 FermatRank56Midwindow.set750) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact n277 c (admitChoice h (req 34360786951 hp) (FermatRank56Midwindow.kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n414 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n274 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set204 FermatRank56Midwindow.set753) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:33273350167∈X
  · exact n275 c (admitChoice h (req 33273350167 hp) (FermatRank56Midwindow.kill33273350167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n276 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n426 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set219 FermatRank56Midwindow.set676) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n427 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set159 FermatRank56Midwindow.set748) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)

end FermatRank58Midwindow
#print axioms FermatRank58Midwindow.n427
