import BinaryChildSieveSets04
import BinaryChildSieveSets05
import BinaryChildSieveSets21
import BinaryRank56Clash04
import BinaryRank56Clash05
import BinaryRank56Clash07
import BinaryRank56Clash08
import BinaryRank56Sets02
import BinaryRank56Sets05
import BinaryRank56Sets06
import BinaryRank56Sets07
import BinaryRank56Sets11
import BinaryRank56Sets23
import BinaryRank56Sets24
import FermatRank58Context
import FermatRank58Tree027
import FermatRank58Tree036

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank58Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n619 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set88 FermatRank56Midwindow.set952) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n609 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set88 FermatRank56Midwindow.set954) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact n610 c (admitChoice h (req 17180131327 hp) (FermatRank56Midwindow.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n619 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n473 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set88 FermatRank56Midwindow.set955) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:16636960663∈X
  · exact n474 c (admitChoice h (req 16636960663 hp) (FermatRank56Midwindow.kill16636960663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n609 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n463 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set88 FermatRank56Midwindow.set977) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:7482723967∈X
  · exact n464 c (admitChoice h (req 7482723967 hp) (FermatRank56Midwindow.kill7482723967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n473 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n461 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set88 FermatRank56Midwindow.set978) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:5091590143∈X
  · exact n462 c (admitChoice h (req 5091590143 hp) (FermatRank56Midwindow.kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n463 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n459 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set88 FermatRank56Midwindow.set979) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4295032831∈X
  · exact n460 c (admitChoice h (req 4295032831 hp) (FermatRank56Midwindow.kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n461 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n625 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set202 FermatRank56Midwindow.set463) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n627 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set207 FermatRank56Midwindow.set461) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n630 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set312 FermatRank56Midwindow.set451) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n633 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s211 FermatWindowSuccessorSieve.s852) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s211 FermatWindowSuccessorSieve.s852 h 5644205722400 32 457231100833153890282131884392817724499059555621517986624920202340110519265840141309566717669488845651968 228615550416617449609127642162041745965664466006650583977251208829531885620770176922108031223230999815981 [180614583116801,1051628286774987864679125857]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n635 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s222 FermatWindowSuccessorSieve.s851) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s222 FermatWindowSuccessorSieve.s851 h 5644095201774 32 13306973389893806587149852443573175359229115306723166005385037599757704228937083399621341872128 6653486694948082133841982028734745963746338727307196884590768959285957524842560688830313911211 [180611046456779,1536882949254670938119551648]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n636 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s191 FermatWindowSuccessorSieve.s848) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n634 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s191 FermatWindowSuccessorSieve.s851) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4398180729727∈X
  · exact n635 c (admitChoice h (req 4398180729727 hp) (FermatRank56Midwindow.kill4398180729727 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n636 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n632 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s191 FermatWindowSuccessorSieve.s852) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4398113619967∈X
  · exact n633 c (admitChoice h (req 4398113619967 hp) (FermatRank56Midwindow.kill4398113619967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n634 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n637 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set244 FermatWindowSuccessorSieve.s874) : False:=by
  exact c.finish FermatRank56Midwindow.set244 FermatWindowSuccessorSieve.s874 h 4398113619967 34 396572659751534873285732571735872226734430410812879497143104682271491921695267421683712 198286329875908908578684585172776968851306497938578646078248706685997010588008997853599 [47654223268986,67886880603577,123679836821998,988446417412318]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n631 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set244 FermatRank56Midwindow.set456) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:3236980172827∈X
  · exact n632 c (admitChoice h (req 3236980172827 hp) (FermatRank56Midwindow.kill3236980172827 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n637 c (exclude h req hp (by decide +kernel))

end FermatRank58Midwindow
#print axioms FermatRank58Midwindow.n631
