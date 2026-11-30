import BinaryChildSieveSets08
import BinaryChildSieveSets09
import BinaryChildSieveSets19
import BinaryChildSieveSets30
import BinaryRank56Clash10
import BinaryRank56Clash11
import BinaryRank56Clash12
import BinaryRank56Sets08
import FermatRank58Clash00
import FermatRank58Context
import FermatRank58Sets00
import FermatRank58Sets01
import FermatRank58Sets02

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank58Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n103 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s329 FermatWindowSuccessorSieve.s1209) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n105 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s351 FermatWindowSuccessorSieve.s779) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n107 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s372 FermatWindowSuccessorSieve.s781) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n109 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X lab1 FermatWindowSuccessorSieve.s1206) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n111 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X lab2 lab100) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n113 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X lab11 lab42) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n115 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X lab23 lab38) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n117 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X lab29 lab39) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n119 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X lab33 lab41) : False:=by
  exact c.finish lab33 lab41 h 2869705156862819 32 812168414464623879719531266215813759717352169208406232270778359104651187883069131800444928 406084207232312081367058206762394348089587998664057289368682165592497647717953767160084273 [91830565019610232,1086109812626518627245756876298896]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n120 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set334 lab95) : False:=by
  exact c.finish FermatRank56Midwindow.set334 lab95 h 828648012613111 33 1586266434501218515077209504327761249447953455485168422403863982626271851334119398047744 793133217250611731465289971866882656452193117566613837593075597424986696550935011258903 [10579697581840747,16732929272674009,43933507728025567]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n118 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set334 lab96) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:360917808476671∈X
  · exact n119 c (admitChoice h (req 360917808476671 hp) (kill360917808476671 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n120 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n116 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set334 lab97) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:237438626791711∈X
  · exact n117 c (admitChoice h (req 237438626791711 hp) (FermatRank56Midwindow.kill237438626791711 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n118 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n114 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set334 lab98) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:180458891050561∈X
  · exact n115 c (admitChoice h (req 180458891050561 hp) (FermatRank56Midwindow.kill180458891050561 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n116 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n112 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set334 lab99) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n113 c (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n114 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n110 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set334 lab100) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369817919487∈X
  · exact n111 c (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n112 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n108 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set334 FermatWindowSuccessorSieve.s1206) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369549481983∈X
  · exact n109 c (admitChoice h (req 70369549481983 hp) (FermatRank56Midwindow.kill70369549481983 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n110 c (exclude h req hp (by decide +kernel))

end FermatRank58Midwindow
#print axioms FermatRank58Midwindow.n108
